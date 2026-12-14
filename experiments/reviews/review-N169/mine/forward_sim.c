// Integer law at Y = 2^n: forward from every seed x0 <= Y, record every path to a target X <= Y with P = 3^a/2^s >= 1.
// Checks: seed <= X always (sign-dependent step); fraction of X with a long (s >= n) R word / G word;
// size of the seed set E_G (first n letters keep all prefixes > 1) against 2^(beta n)/n^1.5;
// Pr_int(max multiplier >= D) against the reference first-crossing bound D^-2; mean #R words per length vs reference.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
#define SMAX 2000
int main(int argc,char**argv){
  int n=atoi(argv[1]); uint64_t Y=1ULL<<n;
  const double L23=1.5849625007211562, l3=log(3), l2=log(2);
  float *mx=malloc(4*(Y+1)); uint8_t *fl=calloc(Y+1,1); uint32_t *cnt=calloc(Y+1,4);
  for(uint64_t i=0;i<=Y;i++) mx[i]=-1e30f;
  static double perlen[SMAX]; memset(perlen,0,sizeof perlen);
  uint64_t EG=0, ED[8]={0}; int Dk[8]={0,1,2,4,8,16,32,64}; // seeds whose first n letters have P_n >= 3^-Dk/2... (1/D with D=3^(k/2))
  uint64_t seedgt=0, maxx=0;
  for(uint64_t x0=1;x0<=Y;x0++){
    uint64_t x=x0; int s=0,a=0,G=1;
    // empty word
    cnt[x0]++; if(mx[x0]<0) mx[x0]=0; perlen[0]+=1;
    for(;;){
      int odd=x&1; x= odd ? (3*x+1)/2 : x/2; s++; a+=odd;
      if(x>maxx) maxx=x; if(x>(1ULL<<62)){fprintf(stderr,"overflow\n");return 1;}
      int Pge1 = a*L23 > s;
      if(!Pge1) G=0;
      if(s==n){ if(G) EG++; double u=a*l3-s*l2; for(int k=0;k<8;k++) if(u >= -Dk[k]*l3/2) ED[k]++; }
      if(x<=Y && Pge1){
        if(x0>x) seedgt++;
        cnt[x]++; float u=(float)(a*l3-s*l2); if(u>mx[x]) mx[x]=u;
        if(s<SMAX) perlen[s]+=1;
        if(s>=n){ fl[x]|=1; if(G) fl[x]|=2; }
      }
      if(x==1 && !(a*l3-s*l2 > log(2.0/3))) break;
      if(s>100000){fprintf(stderr,"long orbit\n");return 1;}
    }
  }
  double beta=0.9499555271883306, lam=0.48807713209387168;
  uint64_t nR=0,nG=0,maxc=0; for(uint64_t X=1;X<=Y;X++){ if(fl[X]&1)nR++; if(fl[X]&2)nG++; if(cnt[X]>maxc)maxc=cnt[X]; }
  printf("n=%d Y=2^%d  max orbit value %llu  seeds larger than their target: %llu (must be 0)\n",n,n,(unsigned long long)maxx,(unsigned long long)seedgt);
  printf("  X with an R word of length>=n: %llu (frac %.4f);  with a G word of length>=n: %llu (frac %.5f)\n",
    (unsigned long long)nR,(double)nR/Y,(unsigned long long)nG,(double)nG/Y);
  printf("  |E_G| (seeds<=Y whose first n letters keep all prefixes >1) = %llu ; 2^(beta n)/n^1.5 = %.1f ; ratio %.2f\n",
    (unsigned long long)EG,pow(2,beta*n)/pow(n,1.5),EG/(pow(2,beta*n)/pow(n,1.5)));
  for(int k=0;k<8;k++){ double Dd=pow(3,Dk[k]/2.0); printf("  |E_D| D=3^(%d/2): %llu <= 2^(beta n) D^lambda = %.0f : %s\n",Dk[k],(unsigned long long)ED[k],pow(2,beta*n)*pow(Dd,lam), ED[k]<=pow(2,beta*n)*pow(Dd,lam)?"ok":"VIOLATED"); }
  printf("  max #R words at one X: %llu\n",(unsigned long long)maxc);
  // Pr_int(max multiplier >= D)
  int ks[]={1,2,3,4,6,8,12,16};
  for(int i=0;i<8;i++){ double t=ks[i]*l3/2; uint64_t c=0; for(uint64_t X=1;X<=Y;X++) if(mx[X]>=t-1e-6) c++;
    printf("  Pr_int(maxP >= 3^(%d/2)) = %.6f   D^-2 = %.6f\n",ks[i],(double)c/Y,exp(-2*t)); }
  // mean # R words of length s vs reference sum_a C(s,a) 3^-a [3^a>=2^s]
  printf("  s : integer mean #R words of length s  vs  reference expectation\n");
  for(int s=0;s<=60;s+= (s<30?3:10)){
    double ref=0; for(int a=0;a<=s;a++) if(s==0 || a*L23>s) ref+=exp(lgamma(s+1)-lgamma(a+1)-lgamma(s-a+1)-a*l3);
    printf("   %3d : %.6f  %.6f\n",s,perlen[s]/Y,ref);
  }
  double tot=0,reft=0; for(int s=0;s<SMAX;s++){tot+=perlen[s]; double ref=0; for(int a=0;a<=s;a++) if(s==0||a*L23>s) ref+=exp(lgamma(s+1)-lgamma(a+1)-lgamma(s-a+1)-a*l3); reft+=ref;}
  printf("  mean |R(X)|: integer %.5f  reference %.5f\n",tot/Y,reft);
  return 0;
}
