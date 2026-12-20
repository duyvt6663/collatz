#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using I=int64_t;
using W=__int128_t;
constexpr int M=20,N=1<<M,Q=8192,C=256;
constexpr I S=1LL<<42;
constexpr I half_pi=6908435304715;
I P[C/2];
struct Point {I x,y;};
Point product(Point a,Point b){
    return {I((W(a.x)*b.x-W(a.y)*b.y)>>42), I((W(a.x)*b.y+W(a.y)*b.x)>>42)};
}
Point root(I u,I period){
    u%=period;
    int quarter=4*u/period;
    I a=W(half_pi)*(4*u%period)/period;
    I c=S,s=a;
    I cos_sum=c,sin_sum=s;
    for(int j=2;j<=22;j+=2){
        c=-I(((W(c)*a>>42)*a>>42)/(j*(j-1)));
        s=-I(((W(s)*a>>42)*a>>42)/(j*(j+1)));
        cos_sum+=c;sin_sum+=s;
    }
    if(quarter==0)return {cos_sum,sin_sum};
    if(quarter==1)return {-sin_sum,cos_sum};
    if(quarter==2)return {-cos_sum,-sin_sum};
    return {sin_sum,-cos_sum};
}
I magnitude(Point z){
    W sq=W(z.x)*z.x+W(z.y)*z.y;
    I r=sqrt(double(sq))+1;
    assert(W(r)*r>=sq && r<=S+65536);
    return (r+65536+255)>>8;
}
I three[M+1];
Point grid[N];
vector<Point> work(N*(M+1));
void evaluate(int u){
    work[0]={S,0};
    for(int i=1;i<=M;i++){
        int h=1<<(i-1);
        for(int j=i;j>=0;j--){
            Point* top=work.data()+j*N;
            if(j==0){
                for(int l=0;l<h;l++) top[l+h]=top[l]={37*top[l].x/100,0};
                continue;
            }
            Point phase=root(three[j-1]*u,2LL*h*Q);
            I stride=(three[j-1]<<(M-i))&(N-1);
            for(int l=0;l<h;l++){
                Point a=(i==j)?Point{0,0}:top[l];
                Point b=product(product(phase,grid[l*stride&(N-1)]),top[l-N]);
                top[l]={(37*a.x+63*b.x)/100,(37*a.y+63*b.y)/100};
                top[l+h]={(37*a.x-63*b.x)/100,(37*a.y-63*b.y)/100};
            }
        }
    }
}
#include <array>
#include <fstream>
#include <iomanip>
#include <string>
constexpr I V=1000000LL<<34;
constexpr I A=1LL<<30;
constexpr I U=1LL<<46;
constexpr I stride=I(N)*Q/C;
constexpr int R=16;
I isqrt_down(I x){
    I z=sqrt(double(x));
    if(z*z>x)z--;
    assert(z*z<=x);
    return z;
}
I slope(I sum){
    assert(0<sum && sum<V+V/1000);
    I y=(sum+V/A-1)/(V/A);
    I d=y;
    for(int a=1;a<R;a*=2)d=isqrt_down(d*A);
    I w=double(y)*y*double(U/A)/d+1;
    assert(w>0 && W(w)*d>=W(y)*y*(U/A) && w<2*U);
    return w;
}
struct Window{int lo,wide;I high;};
int id(int i){return min(i%C,C-1-i%C);}
int indexOf[M+1][C][2];
vector<Window> rows;
void init(){
    for(int j=0;j<=M;j++){
        I wide=three[j]/stride;
        for(int z=0;z<=1;z++)for(int k=0;k<C;k++){
            int found=-1;
            for(int i=0;i<(int)rows.size();i++)if(rows[i].lo==k&&rows[i].wide==wide+z)found=i;
            if(found<0){
                I v=0;
                for(int a=0;a<=wide+z;a++)v=max(v,P[id(k+a)]);
                found=rows.size();
                rows.push_back({k,int(wide)+z,v});
            }
            indexOf[j][k][z]=found;
        }
    }
}
int main(int argc,char**argv){
    assert(argc==4);
    int first=stoi(argv[1]),last=stoi(argv[2]);
    assert(0<=first && first<last && last<=Q/2);
    for(I& p:P){
        double x; cin>>x;
        p=llround(x*1000000);
        assert(cin&&p>=300000&&p<=1000000);
    }
    three[0]=1;
    for(int j=1;j<=M;j++)three[j]=3*three[j-1];
    for(int l=0;l<N;l++)grid[l]=root(l,N);
    init();
    ofstream dest(argv[3],ios::binary);
    assert(dest);
    vector<I> prev(N*(M+1)),left(N),right(N);
    vector<int16_t> ptr(N*(M+1));
    assert(rows.size()<(1<<15));
    vector<W> lower(rows.size()),upper(rows.size());
    evaluate(first);
    for(int i=0;i<(M+1)*N;i++)prev[i]=magnitude(work[i]);
    double peak=0;
    for(int u=first;u<last;u++){
        evaluate(u+1);
        fill(left.begin(),left.end(),0);
        fill(right.begin(),right.end(),0);
        for(int j=0;j<=M;j++){
            I shift=three[j]*u, step=three[j]&(N-1);
            for(int l=0;l<N;l++){
                I base=((l*step)&(N-1))*Q+shift;
                int k=(base/stride)%C;
                int extra=base%stride+three[j]%stride>=stride;
                int code=indexOf[j][k][extra];
                int slot=j*N+l;
                ptr[slot]=code;
                I high=rows[code].high;
                I r=magnitude(work[slot]);
                work[slot]={high*prev[slot], high*r};
                left[l]+=work[slot].x;
                right[l]+=work[slot].y;
                prev[slot]=r;
            }
        }
        for(int l=0;l<N;l++){left[l]=slope(left[l]);right[l]=slope(right[l]);}
        fill(lower.begin(),lower.end(),0);
        fill(upper.begin(),upper.end(),0);
        for(int j=0;j<=M;j++)for(int l=0;l<N;l++){
            int slot=j*N+l;
            int code=ptr[slot];
            lower[code]+=W(left[l])*work[slot].x;
            upper[code]+=W(right[l])*work[slot].y;
        }
        W firstSum=0,secondSum=0;
        for(auto v:lower)firstSum+=v;
        for(auto v:upper)secondSum+=v;
        double ratio=(pow(double(max(firstSum,secondSum))/U/V,16./47)+.00173)*1000000/P[u*C/Q];
        if(ratio>peak){peak=ratio;cout<<"peak "<<u<<" "<<setprecision(10)<<ratio<<endl;}
        dest.write((char*)lower.data(),lower.size()*sizeof(W));
        dest.write((char*)upper.data(),upper.size()*sizeof(W));
        if(u%32==31){cout<<"rows "<<u+1<<" "<<rows.size()<<endl;dest.flush();}
        assert(dest);
    }
    dest.close();
    assert(dest);
}
