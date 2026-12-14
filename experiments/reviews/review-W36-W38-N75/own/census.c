// Independent census for W36: first sustained crossings by direct window minima.
// For every k-bit start x (all of [B/2,B), no mod-4 shortcut), follow the stopped
// path (positive-time values > B), compute every complete k-window minimum with a
// deque, take strict prefix records, and emit (u, lo, hi): u is recorded for the
// integer thresholds z in [lo, hi). Union per u in general (no shared-endpoint
// assumption). Also computes R(k,h) from W28's label definition on stopped paths.
// usage: census kmin kmax sign highband
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 V;
typedef struct { V u, lo, hi; } Rec;
static int sign_;
static V step(V x){ return (x&1) ? (3*x + (V)(sign_>0?1:0) - (V)(sign_<0?1:0))/2 : x/2; }
static int cmp(const void*a,const void*b){const Rec*p=a,*q=b; if(p->u!=q->u) return p->u<q->u?-1:1; if(p->lo!=q->lo) return p->lo<q->lo?-1:1; return 0;}
static int bl(V x){int n=0; while(x){n++; x>>=1;} return n;}
static void pr(V x){char b[50];int i=49;b[i]=0;if(!x){printf("0");return;}while(x){b[--i]='0'+(int)(x%10);x/=10;}printf("%s",b+i);}
int main(int argc,char**argv){
  int kmin=atoi(argv[1]),kmax=atoi(argv[2]); sign_=atoi(argv[3]); int hb=atoi(argv[4]);
  int LIM=100000; V *path=malloc(sizeof(V)*(LIM+2)); V *mins=malloc(sizeof(V)*(LIM+2)); int *dq=malloc(sizeof(int)*(LIM+2));
  for(int k=kmin;k<=kmax;k++){
    V B=(V)1<<k; size_t cap=1<<20, n=0; Rec*rec=malloc(sizeof(Rec)*cap);
    unsigned long long kept=0; V summ1=0; V Dstart[130]; memset(Dstart,0,sizeof Dstart);
    unsigned long long R[130]; memset(R,0,sizeof R); unsigned long long unresolved=0;
    // R: distinct first arrivals per level -> collect arrivals then dedupe per level
    size_t acap=1<<16, an=0; V *arr=malloc(sizeof(V)*acap); int *alev=malloc(sizeof(int)*acap);
    for(V x=B/2;x<B;x++){
      int len=0; V y=x; path[0]=x;
      while(1){ y=step(y); if(y<=B) break; if(len>=LIM){unresolved++; break;} path[++len]=y; }
      if(len>=LIM) continue;
      if(len<k) continue;            // no complete window
      kept++;
      // sliding min over path[1..len], window k: m_i = min(path[i..i+k-1]), i=1..len-k+1
      int h=0,t=0, nw=0;
      for(int i=1;i<=len;i++){
        while(t>h && path[dq[t-1]]>=path[i]) t--; dq[t++]=i;
        if(dq[h]<=i-k) h++;
        if(i>=k){ mins[++nw]=path[dq[h]]; }
      }
      summ1+=mins[1];
      for(int j=0;j<128;j++){ V z=(V)1<<j; if(z>=B && z<mins[1]) Dstart[j]++; }
      V best=mins[1];
      for(int i=2;i<=nw;i++) if(mins[i]>best){
        if(n==cap){cap*=2; rec=realloc(rec,sizeof(Rec)*cap);} rec[n].u=path[i-1]; rec[n].lo=best; rec[n].hi=mins[i]; n++; best=mins[i]; }
      // R(k,h): first arrival per level l>k at retained label (W28): odd y, bitlen l,
      // next odd value > 2^l, T^j(y) > 2^(l-1) for j=1..l
      unsigned char seen[130]; memset(seen,0,sizeof seen);
      for(int i=1;i<=len;i++){ V v=path[i]; if(!(v&1)) continue; int l=bl(v); if(l<=k || seen[l]) continue;
        V w=3*v+(sign_>0?1:0)-(sign_<0?1:0); while(!(w&1)) w>>=1; if(w<=((V)1<<l)) continue;
        int ok=1; V q=v; for(int j=1;j<=l;j++){ q=step(q); if(q<=((V)1<<(l-1))){ok=0;break;} }
        if(!ok) continue; seen[l]=1;
        if(an==acap){acap*=2; arr=realloc(arr,sizeof(V)*acap); alev=realloc(alev,sizeof(int)*acap);} arr[an]=v; alev[an]=l; an++; }
    }
    // dedupe arrivals per level
    for(size_t i=0;i<an;i++){ int dup=0; (void)dup; }
    { // sort by (level,value)
      Rec *tmp=malloc(sizeof(Rec)*(an+1)); for(size_t i=0;i<an;i++){tmp[i].u=(V)alev[i]; tmp[i].lo=arr[i]; tmp[i].hi=0;}
      qsort(tmp,an,sizeof(Rec),cmp); for(size_t i=0;i<an;i++){ if(i&&tmp[i].u==tmp[i-1].u&&tmp[i].lo==tmp[i-1].lo) continue; R[(int)tmp[i].u]++; } free(tmp); }
    qsort(rec,n,sizeof(Rec),cmp);
    V sumc=0; unsigned long long ncontrib=0; unsigned long long Du[130]; memset(Du,0,sizeof Du);
    unsigned long long bandN[130]; memset(bandN,0,sizeof bandN);
    for(size_t i=0;i<n;){
      size_t j=i; V u=rec[i].u; // union of intervals for this u
      V tot=0, curlo=rec[i].lo, curhi=rec[i].hi; int hits[130]; memset(hits,0,sizeof hits);
      // collect merged pieces
      while(j<n && rec[j].u==u){
        if(rec[j].lo>curhi){ tot+=curhi-curlo; for(int b=0;b<128;b++){V z=(V)1<<b; if(z>=curlo&&z<curhi) hits[b]=1;} curlo=rec[j].lo; curhi=rec[j].hi; }
        else if(rec[j].hi>curhi) curhi=rec[j].hi; j++; }
      tot+=curhi-curlo; for(int b=0;b<128;b++){V z=(V)1<<b; if(z>=curlo&&z<curhi) hits[b]=1;}
      if(tot>0){ ncontrib++; bandN[bl(u)-1-k]++; }
      for(int b=0;b<128;b++) Du[b]+=hits[b];
      sumc+=tot;
      if(k==29 && sign_>0 && u>=(B<<hb)){ // print high contributor: u, g (direct), credit, #paths
        V q=u, low=0; int ok=1; for(int s=1;s<=k;s++){ q=step(q); if(q<=u){ok=0;break;} if(!low||q<low) low=q; }
        printf("HIGH "); pr(u); printf(" "); pr(ok?low-u:0); printf(" "); pr(tot); printf(" %zu\n", j-i); }
      i=j; }
    V W=summ1+sumc;
    printf("k %d sign %d kept %llu unresolved %llu summ1 ",k,sign_,kept,unresolved); pr(summ1); printf(" sumc "); pr(sumc);
    printf(" W "); pr(W); printf(" contrib %llu W/B2 %.6f half_ok %d\n", ncontrib, (double)W/((double)B*(double)B), 2*W<=B*B);
    printf("D %d",k); int mono=1; unsigned long long prev=~0ULL; for(int b=k;b<128;b++){ unsigned long long d=Dstart[b]+Du[b]; printf(" %llu",d); if(d>prev) mono=0; prev=d; if(!d) break; } printf("\n");
    printf("R %d",k); int rok=1; for(int hh=1;hh<=k+40 && k+hh<128;hh++){ unsigned long long d=Dstart[k+hh-1]+Du[k+hh-1]; printf(" %llu/%llu",R[k+hh],d); if(R[k+hh]>d) rok=0; if(!R[k+hh]&&!d) break; } printf("\n");
    printf("BAND %d",k); for(int b=0;b<100;b++) if(bandN[b]) printf(" %d:%llu",b,bandN[b]); printf("\n");
    printf("CHECK %d monotone %d R_le_D %d\n",k,mono,rok);
    fflush(stdout); free(rec); free(arr); free(alev);
  }
}
