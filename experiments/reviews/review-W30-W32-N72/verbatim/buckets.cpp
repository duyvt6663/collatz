#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using U=std::uint64_t;
U step(U x){return (x&1)?(3*x+1)/2:x/2;}
int main(){
    for(int k=2;k<=29;++k){
        U B=U(1)<<k;
        std::vector<U> endpoints;
        for(U x=(2*B/3)|3;x<B;x+=4){
            U y=x;
            for(int i=0;i<k;++i){
                y=step(y);
                if(y<=B)break;
            }
            if(y>B)endpoints.push_back(y);
        }
        auto starts=endpoints.size();
        std::sort(endpoints.begin(),endpoints.end());
        auto last=std::unique(endpoints.begin(),endpoints.end());
        endpoints.erase(last,endpoints.end());
        int full=0;
        for(int s=1;s<=k;++s){
            if(k<29 && (U(1)<<s)>endpoints.size())break;
            if(k==29 && s>20 && s!=24 && s!=29)continue;
            U mask=(U(1)<<s)-1;
            std::vector<U> residues;
            for(auto y:endpoints)residues.push_back(y&mask);
            std::sort(residues.begin(),residues.end());
            U used=0,worst=0,examples=0,single=0;
            for(size_t i=0;i<residues.size();){
                size_t j=i+1;
                while(j<residues.size()&&residues[j]==residues[i])++j;
                ++used;
                if(j-i>worst)worst=j-i;
                if(j-i==1)++single;
                if(residues[i]==(84119225435ULL&mask))examples=j-i;
                i=j;
            }
            if(used==mask+1)full=s;
            if(k==29)std::cout<<"tail "<<s<<" "<<used<<" "<<worst<<" "<<single<<" "<<examples<<"\n";
            if(k<29 && used!=mask+1)break;
        }
        std::cout<<"level "<<k<<" "<<starts<<" "<<endpoints.size()<<" "<<full<<std::endl;
    }
}
