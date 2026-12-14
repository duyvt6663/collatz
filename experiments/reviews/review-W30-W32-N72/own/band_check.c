// Independent check of W32: direct counts, <=2 successes per word per interval,
// comparison tree in exact integer arithmetic, and the analytic constant.
// Rules: sgn=+1 is 3x+1, sgn=-1 is 3x-1 (mirror). Usage: band_check kmin kmax hmin hmax sgn
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 I;
typedef long long L;
static int K,Hh,N,SG; static L B,H;
static L stepf(L v){ return (v&1)? (3*v+SG)/2 : v/2; }
// comparison DFS: value = num / 2^i (num exact), returns number of successful words (weighted by completions)
// also accumulates sum over all 2^n words of terminal value * 2^n (as numerator over 2^n)
static I sumterm; // sum of terminal values scaled by 2^N
static L tree(I num,int i){
  // value v = num / 2^i
  I Bi=(I)B<<i, Hi=(I)H<<i;
  if(num>Hi){ sumterm += (num<<(N-i)) * ((I)1<<(N-i)); return 1L<<(N-i); }
  if(num<=Bi || i==N){ sumterm += (num<<(N-i)) * ((I)1<<(N-i)); return 0; }
  // even branch: v/2 = num/2^(i+1); odd branch: (3v+SG)/2 = (3num + SG*2^i)/2^(i+1)
  return tree(num,i+1)+tree(3*num+(I)SG*((I)1<<i),i+1);
}
int main(int argc,char**argv){
  int kmin=atoi(argv[1]),kmax=atoi(argv[2]),hmin=atoi(argv[3]),hmax=atoi(argv[4]); SG=atoi(argv[5]);
  int fails=0,pairs=0;
  for(K=kmin;K<=kmax;K++){
    N=K-7; B=1L<<K; L W=3L<<N; L M=1L<<N;
    for(Hh=hmin;Hh<=hmax;Hh++){
      H=B<<Hh; pairs++;
      // direct count, and per-interval per-word multiplicity
      L total=0, worst=0; L covered=0;
      unsigned char *cnt=calloc(M,1);
      double maxratio=0;
      for(int j=1;j<=43;j++){
        L U=B+(L)j*W; L lo=U-W+1, hi=U< 2*B-1? U: 2*B-1;
        memset(cnt,0,M); L cj=0;
        for(L y=lo;y<=hi;y++){
          if(y%3==0) continue;
          L v=y; int ok=0;
          for(int i=0;i<N;i++){ v=stepf(v); if(v<=B)break; if(v>H){ok=1;break;} }
          if(ok){ cj++; unsigned c=++cnt[y&(M-1)]; if(c>worst)worst=c; }
        }
        sumterm=0;
        L words=tree((I)U,0);
        // average terminal = sumterm / 2^N / 2^N ; check <= U + N/4  <=> sumterm*4 <= (4U+N) 2^(2N)
        if(sumterm*4 > ((I)(4*U+N))<<(2*N)){ printf("AVG FAIL k=%d h=%d j=%d\n",K,Hh,j); fails++; }
        // per-interval bound p_j (H - B/2) <= U + N/4 - B/2
        if((I)words*(4*H-2*B) > ((I)(4*U-2*B+N))<<N){ printf("P FAIL\n"); fails++; }
        if(cj>2*words){ printf("COUNT FAIL k=%d h=%d j=%d %lld %lld\n",K,Hh,j,cj,words); fails++; }
        total+=cj; covered+=2*words;
      }
      free(cnt);
      // analytic: covered <= 44763/57344 * 2^(k-h)
      if(((I)covered*57344)<<Hh > (I)44763<<K){ printf("CONST FAIL\n"); fails++; }
      if(worst>2){ printf("WORD FAIL k=%d h=%d worst=%lld\n",K,Hh,worst); fails++; }
      printf("%d %d %lld %lld %.4f %.4f %lld\n",K,Hh,total,covered,(double)total/(1L<<(K-Hh)),(double)covered/(1L<<(K-Hh)),worst);
    }
  }
  printf("pairs=%d fails=%d\n",pairs,fails);
  return fails!=0;
}
