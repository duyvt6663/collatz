// Shortcut parity cylinders for (N,Q,B) = (36,11,71) for exact detection at 72.
#include <cassert>
#include <cstdint>
#include <cstdio>
#ifdef NDEBUG
#error Keep assertions enabled
#endif
using W=uint64_t;
using U=unsigned __int128;
constexpr int N=36, Q=11, B=71;
constexpr int cap30[]={0,30,35,38,41,45,49,55,60,62,63,65};
static W pow3[N+1], leaves[N+1][N+1][Q+1][2];
static W states=0, checked=0, hi=0, first=0, tied=0;
// j odd steps and k completed rises in an i-bit prefix. The actual
// current value is below 3^j * 2^(N-i). Bound all remaining rises.
static bool safe(int i,int j,int k) {
    if (k==Q) return true; // i <= N < B
    const int L=Q-k;
    const W a=pow3[j]-1;
    int h=N-i+(a ? 64-__builtin_clzll(a) : 0);
    if (h<=30 && j+cap30[L]<=B) return true;
    if (L<=4 && h<=38 && j+51-(4-L)<=B) return true;
    return L==1 && j+h<=B;
}
static void replay(W x,W w,int j,int k) {
    U z=w;
    assert(x>0 && x<(W(1)<<N) && (x&1) && z>0);
    ++checked;
    while (k<Q) {
        while (!(z&1)) z>>=1;
        do {
            assert(z<=(~U(0)-1)/3);
            z=(3*z+1)>>1;
            ++j;
        } while (z&1);
        ++k;
    }
    if (j>72) { std::printf("violation %llu %d\n",(unsigned long long)x,j); std::fflush(stdout); }
    assert(j<=72);
    if (W(j)>hi) { hi=j; first=x; tied=0; }
    if (W(j)==hi) { if (x<first) first=x; ++tied; }
}
// x is the low residue. v is its exact value after the known steps.
// Set the next bit to choose the requested parity, then take one step.
static void walk(int i,int j,int k,int p,W x,W v) {
    ++states;
    assert(v<pow3[j]);
    // If the next state is even it closes a pending final run.
    if (i==N) { replay(x,v,j,k+(p && !(v&1)));return; }
    int b=v&1;
    if (leaves[i+1][j][k+p][0]) {
        W w=v+(b ? pow3[j] : 0);
        walk(i+1,j,k+p,0,x+(W(b)<<i),w>>1);
    }
    if (leaves[i+1][j+1][k][1]) {
        W w=v+(b ? 0 : pow3[j]);
        walk(i+1,j+1,k,1,x+(W(1-b)<<i),(3*w+1)>>1);
    }
}
int main(){
    static_assert(N<=36 && Q<=11 && B>=N);
    pow3[0]=1;
    for(int i=1;i<=N;++i) pow3[i]=pow3[i-1]*3;
    for(int i=N;i>=1;--i) for(int j=1;j<=i;++j)
      for(int k=0;k<Q;++k) for(int p=0;p<=1;++p) if(!safe(i,j,k))
        leaves[i][j][k][p]=(i==N) ? 1 :
          leaves[i+1][j][k+p][0]+leaves[i+1][j+1][k][1];
    if (leaves[1][1][0][1]) walk(1,1,0,1,1,2);
    assert(checked==leaves[1][1][0][1]);
    assert(hi==72 && tied==1 && first==37204553343ULL);
    std::printf("%llu %llu %llu %llu %llu\n",
                (unsigned long long)states, (unsigned long long)checked,
                (unsigned long long)hi, (unsigned long long)first, (unsigned long long)tied);
}
