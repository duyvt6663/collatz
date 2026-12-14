/* Independent census for W43: for each k-bit start x in [B/2,B), B=2^k, follow T (3x+1)/2 / x/2
   until the first positive-time value <= B.
   S   = number of starts whose first k values all exceed B (the W33 quantity),
   D_h = distinct W36 inputs: input just before the first k consecutive values > 2^(k+h),
   R_h = distinct W28 first arrivals in P_(k+h) from starts in P_k.
   usage: census kmin kmax */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
#define MAXP 200000
#define NH 5
static const int HS[NH]={0,1,2,3,8};
static u128 path[MAXP];
static int cmp(const void*a,const void*b){u128 x=*(u128*)a,y=*(u128*)b;return x<y?-1:x>y;}
static long uniq(u128*a,long n){if(!n)return 0;qsort(a,n,sizeof(u128),cmp);long m=1;for(long i=1;i<n;i++)if(a[i]!=a[m-1])a[m++]=a[i];return m;}
static int inP(int i,int len,int level){ /* membership of path[i] in P_level; needs path[i+1..i+level] */
  u128 Z=(u128)1<<level, v=path[i];
  if(!(v&1) || !(v>Z/2 && v<Z)) return 0;
  if(i+level>=len) return 0;
  if(!(path[i+1]&1) || path[i+1]<=Z) return 0;
  for(int j=i+1;j<=i+level;j++) if(path[j]<=Z/2) return 0;
  return 1;
}
int main(int argc,char**argv){
  int kmin=atoi(argv[1]),kmax=atoi(argv[2]);
  for(int k=kmin;k<=kmax;k++){
    u128 B=(u128)1<<k; long cap=1<<23, nd[NH]={0}, nr[NH]={0}; long S=0, PK=0;
    u128 *D[NH],*R[NH];
    for(int hi=0;hi<NH;hi++){int h=hi;D[h]=malloc(cap*sizeof(u128));R[h]=malloc(cap*sizeof(u128));}
    for(u128 x=B/2;x<B;x++){
      if(!(x&1)) continue;                 /* even start: x/2 <= B stops at time 1 */
      if((3*x+1)/2<=B) continue;
      int len=0; path[len++]=x; u128 v=x;
      for(;;){ v=(v&1)?(3*v+1)/2:v/2; if(len>=MAXP){fprintf(stderr,"long\n");exit(1);} path[len++]=v; if(v<=B) break; }
      /* path[1..len-2] > B, path[len-1] <= B (stop) */
      int alive=len-2; /* number of positive-time values above B */
      if(alive<k) continue;
      S++;
      int inPk=inP(0,len,k) ; /* P_k uses values > B/2, all fine */
      if(inPk) PK++;
      for(int hi=0;hi<NH;hi++){ int hh=HS[hi]; int h=hi;
        u128 z=(u128)1<<(k+hh);
        /* W36: first i>=1 with path[i..i+k-1] > z, window before the stop */
        int run=0;
        for(int i=1;i<=len-2;i++){
          if(path[i]>z){ run++; if(run==k){ int start=i-k+1; D[h][nd[h]++]=path[start-1]; break; } }
          else run=0;
        }
        if(inPk && hh>0){
          for(int i=1;i<=len-2;i++) if(inP(i,len-1,k+hh)){ R[h][nr[h]++]=path[i]; break; }
        }
        if(nd[h]>=cap||nr[h]>=cap){fprintf(stderr,"cap\n");exit(1);}
      }
    }
    printf("k %d S %ld Pk %ld",k,S,PK);
    for(int h=0;h<NH;h++) printf(" | h%d D %ld R %ld",HS[h],uniq(D[h],nd[h]),uniq(R[h],nr[h]));
    printf("\n"); fflush(stdout);
    for(int h=0;h<NH;h++){free(D[h]);free(R[h]);}
  }
}
