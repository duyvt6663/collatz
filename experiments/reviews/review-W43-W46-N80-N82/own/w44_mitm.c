/* Independent meet-in-the-middle for W44 (own decomposition, not the author's code).
   y_0 = (x+5)/2. A word d_0..d_{n-1} in {0,1} (A=0, B=1) is realised by exactly the y_0 with
   y_0 == sum d_i w_i (mod 8^n), w_i = -8^i 9^(-i-1).  High-half weights are multiples of 8^h, so
   y = a + 8^h * ((b + Hh) mod 8^(n-h)) where low sum = a + 8^h b.
   mode "test": compare with direct raw-Collatz enumeration for small k,n.
   mode "count": all y in [3, 2^(K-1)+2] (odd x < 2^K) for n=38, K=80; replay each with raw T.
   mode "min":   smallest y >= 3 for n=42. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static void pr(u128 x){char s[64];int i=63;s[i]=0;if(!x)s[--i]='0';while(x){s[--i]='0'+(int)(x%10);x/=10;}printf("%s",s+i);}
static int cmp64(const void*a,const void*b){u64 x=*(u64*)a,y=*(u64*)b;return x<y?-1:x>y;}
static u128 inv9(void){u128 t=1;for(int i=0;i<8;i++)t=t*(2-9*t);return t;} /* mod 2^128 */
static int n_,h_; static u128 Mmask,M; static u64 N2,P8h; static u64*hi; static long nhi; static u128*lo; static long nlo;
static void setup(int n,int h){
  n_=n;h_=h; M=(u128)1<<(3*n); Mmask=M-1; P8h=(u64)1<<(3*h); N2=(u64)1<<(3*(n-h));
  u128 iv=inv9(), w[64]; u128 p8=1, pi=iv; /* p8=8^i, pi=9^-(i+1) */
  for(int i=0;i<n;i++){ w[i]=((u128)0-(p8*pi))&Mmask; p8*=8; pi*=iv; }
  nlo=1L<<h; nhi=1L<<(n-h); lo=malloc(nlo*sizeof(u128)); hi=malloc(nhi*sizeof(u64));
  lo[0]=0; for(int i=0;i<h;i++) for(long j=0;j<(1L<<i);j++) lo[j+(1L<<i)]=(lo[j]+w[i])&Mmask;
  u128 *tmp=malloc(nhi*sizeof(u128)); tmp[0]=0;
  for(int i=h;i<n;i++) for(long j=0;j<(1L<<(i-h));j++) tmp[j+(1L<<(i-h))]=(tmp[j]+w[i])&Mmask;
  for(long j=0;j<nhi;j++){ if(tmp[j]%P8h){fprintf(stderr,"high weight not divisible\n");exit(1);} hi[j]=(u64)(tmp[j]/P8h); }
  free(tmp); qsort(hi,nhi,sizeof(u64),cmp64);
}
static long lb(u64 v){long l=0,r=nhi;while(l<r){long m=(l+r)/2;if(hi[m]<v)l=m+1;else r=m;}return l;}
static long ub(u64 v){long l=0,r=nhi;while(l<r){long m=(l+r)/2;if(hi[m]<=v)l=m+1;else r=m;}return l;}
static u128 found[1<<16]; static long nf;
static void collect(u128 Y){ /* all y in [3,Y] */
  nf=0;
  for(long j=0;j<nlo;j++){
    u128 L=lo[j]; u64 a=(u64)(L%P8h); u64 b=(u64)(L/P8h);
    if((u128)a>Y) continue;
    u64 t0=(a>=3)?0:1; u128 t1w=(Y-a)/P8h; u64 t1=(t1w>=N2)?N2-1:(u64)t1w; if(t0>t1) continue;
    /* need (b+H) mod N2 in [t0,t1]  <=> H in [t0-b, t1-b] mod N2 */
    for(int part=0;part<2;part++){
      long long lo_=(long long)t0-(long long)b + (part? (long long)N2:0);
      long long hi_=(long long)t1-(long long)b + (part? (long long)N2:0);
      if(hi_<0||lo_>=(long long)N2) continue; if(lo_<0)lo_=0; if(hi_>=(long long)N2)hi_=N2-1;
      for(long i=lb((u64)lo_);i<ub((u64)hi_);i++){ u64 t=(b+hi[i])%N2; found[nf++]=(u128)a+(u128)P8h*t; }
    }
  }
}
static u128 minimum(void){ u128 best=0; int have=0;
  for(long j=0;j<nlo;j++){
    u128 L=lo[j]; u64 a=(u64)(L%P8h); u64 b=(u64)(L/P8h); u64 t0=(a>=3)?0:1;
    /* smallest t>=t0 of (b+H) mod N2: candidates H>=N2-b+t0 (wrap) and H>= t0-b (no wrap) */
    u128 cand[2]; int nc=0; long i;
    i=lb(N2-b+t0 > N2 ? N2 : N2-b+t0); if(b>=t0 && i<nhi && hi[i]>=N2-b+t0-0) { cand[nc++]=(u128)(b+hi[i]-N2); }
    if(b<t0){ i=lb(t0-b); if(i<nhi) cand[nc++]=(u128)b+hi[i]; }
    else if(nhi>0){ /* no-wrap smallest: H with b+H<N2, minimal H */ if(b+hi[0]<N2) cand[nc++]=(u128)b+hi[0]; }
    for(int c=0;c<nc;c++){ u128 t=cand[c]; if(t<t0) continue; u128 y=(u128)a+(u128)P8h*t; if(!have||y<best){best=y;have=1;} }
  }
  return best; }
static int blocks(u128 x,int cap){ int c=0; while(c<cap && (x&1)){ int bl[3]; for(int s=0;s<3;s++){bl[s]=(int)(x&1); x=(x&1)?(3*x+1)/2:x/2;} int A=(bl[0]&&bl[1]&&!bl[2]), Bk=(bl[0]&&!bl[1]&&bl[2]); if(!(A||Bk)||!(x&1)) break; c++; } return c; }
int main(int argc,char**argv){
  if(!strcmp(argv[1],"test")){ long bad=0,cases=0;
    for(int k=4;k<=22;k++) for(int n=1;n<=9;n++){ u128 Y=((u128)1<<(k-1))+2; if(((u128)1<<(3*n))<=Y) continue;
      setup(n,n/2); collect(Y); long cnt=0;
      for(u128 x=1;x<((u128)1<<k);x+=2) if(blocks(x,n)>=n) cnt++;
      long ok=1; for(long i=0;i<nf;i++){ if(blocks(2*found[i]-5,n)<n) ok=0; }
      if(cnt!=nf||!ok) bad++; cases++; free(lo); free(hi); }
    printf("test cases %ld disagreements %ld\n",cases,bad); return 0; }
  if(!strcmp(argv[1],"count")){ setup(38,19); u128 Y=((u128)1<<79)+2; collect(Y);
    /* sort found */ for(long i=0;i<nf;i++)for(long j=i+1;j<nf;j++) if(found[j]<found[i]){u128 t=found[i];found[i]=found[j];found[j]=t;}
    printf("n=38 starts below 2^80: %ld\n",nf);
    for(long i=0;i<nf;i++){ u128 x=2*found[i]-5; pr(x); int c=blocks(x,1000); printf("  odd-ended blocks %d\n",c);} return 0; }
  if(!strcmp(argv[1],"min")){ setup(42,21); u128 y=minimum(); u128 x=2*y-5; printf("n=42 min seed y="); pr(y); printf(" x="); pr(x); printf(" blocks %d\n",blocks(x,1000));
    u128 Y=((u128)1<<85)+2; collect(Y); printf("n=42 starts below 2^86: %ld\n",nf); for(long i=0;i<nf;i++){pr(2*found[i]-5);printf("\n");}
    /* brute check: no smaller y among the found list */ return 0; }
}
