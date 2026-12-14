/* Independent check of W25/W26/N69 (written from the definitions in W25, not from W26's code).
   For each starting level k: enumerate P_k by brute force over the band, replay each orbit to 1 with the
   shortcut map, and record the first label at every level above k (all dips allowed). R(k,h) = number of
   distinct such labels at level k+h. Also checks section 3 (3^u > 2^(k-2)) on every member of P_k.
   usage: frontier kmin kmax [sign]; sign -1 runs the 3x-1 mirror, stopping at its cycles {1}, {5,7}, {17,...} */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128;
static int bl(u128 x){int n=0;while(x){x>>=1;n++;}return n;}
static int S=1;
static u128 T(u128 x){return (x&1)?(3*x+S)/2:x/2;}
static int stop(u128 x){ if(x==1)return 1; if(S==1)return 0; switch((int)(x<200?x:0)){case 5:case 7:case 10:case 17:case 25:case 37:case 55:case 82:case 41:case 61:case 91:case 136:case 68:case 34:return 1;} return 0;}
/* label test straight from the W25 definition; returns 1/0, and u = odd steps among first k */
static int is_label(u128 x,int *u){
  if(x<=1||!(x&1))return 0;
  int k=bl(x); u128 B=(u128)1<<k;
  u128 w=3*x+S; while(!(w&1))w>>=1;
  if(w<=B)return 0;
  int odd=0; u128 y=x;
  for(int j=1;j<=k;j++){ if(y&1)odd++; y=T(y); if(y<=B/2)return 0; }
  if(u)*u=odd; return 1;
}
static int cmp(const void*a,const void*b){u128 x=*(u128*)a,y=*(u128*)b;return x<y?-1:x>y;}
int main(int c,char**v){
  int kmin=atoi(v[1]),kmax=atoi(v[2]); if(c>3)S=atoi(v[3]);
  for(int k=kmin;k<=kmax;k++){
    u128 B=(u128)1<<k;
    size_t cap=1<<20,n=0; u128*P=malloc(cap*sizeof(u128));
    long ports=0; int badsec3=0;
    for(u128 x=B/2+1;x<B;x+=2){
      u128 w=3*x+S; while(!(w&1))w>>=1;
      if(w>B)ports++;
      int u; if(is_label(x,&u)){
        if(n==cap){cap*=2;P=realloc(P,cap*sizeof(u128));}
        P[n++]=x;
        if(!(pow(3,u)>pow(2,k-2)))badsec3++;
      }
    }
    /* arrivals: per level up to k+200 */
    int H=260; size_t*cnt=calloc(H,sizeof(size_t)),*cp=calloc(H,sizeof(size_t)); u128**A=calloc(H,sizeof(u128*));
    for(size_t i=0;i<n;i++){
      u128 x=P[i]; int rec=k; long steps=0;
      while(!stop(x)){
        x=T(x); steps++;
        if(steps>100000){printf("long orbit\n");return 1;}
        if((x&1)&&bl(x)>rec&&is_label(x,0)){
          int l=bl(x);
          if(l!=rec+1){printf("JUMP of two levels at k=%d start\n",k);return 1;}
          int h=l-k; if(h>=H){printf("H overflow\n");return 1;}
          if(cnt[h]==cp[h]){cp[h]=cp[h]?2*cp[h]:1024;A[h]=realloc(A[h],cp[h]*sizeof(u128));}
          A[h][cnt[h]++]=x; rec=l;
        }
      }
    }
    printf("s=%+d k=%d ports=%ld |P_k|=%zu sec3_violations=%d R:",S,k,ports,n,badsec3);
    printf(" %zu",n);
    int boundok=1; int maxh=0; double tight=1e9; int th=-1;
    for(int h=1;h<H;h++){
      if(!cnt[h])continue;
      qsort(A[h],cnt[h],sizeof(u128),cmp);
      size_t m=1; for(size_t j=1;j<cnt[h];j++) if(A[h][j]!=A[h][m-1]) A[h][m++]=A[h][j];
      printf(" %zu",m); maxh=h;
      if(ldexp((double)m,h)>ldexp(1.0,k))boundok=0;
      double slack=(k-h)-log2((double)m); if(slack<tight){tight=slack;th=h;}
    }
    printf(" 0 | last_h=%d bound_R<=2^(k-h)=%s min_slack_bits=%.2f(at h=%d)\n",maxh,boundok?"holds":"FAILS",tight,th);
    fflush(stdout);
    for(int h=0;h<H;h++)free(A[h]); free(A);free(cnt);free(cp);free(P);
  }
}
