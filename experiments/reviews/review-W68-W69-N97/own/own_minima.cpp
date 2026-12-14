// own_minima.cpp - brute-force least positive start M_n for n <= 36 by lifting one base-8 digit per letter.
// u -> (9u+d)/8 with d = 0 (A, u = 0 mod 8) or d = 1 (B, u = 7 mod 8); no two consecutive A.
#include <cstdio>
typedef unsigned __int128 u128;
static const int N=36;
static u128 best[N+1], p8[N+1], p9[N+1];
static void pr(u128 x){char b[50];int i=49;b[i]=0;if(!x){printf("0");return;}while(x){b[--i]='0'+(int)(x%10);x/=10;}printf("%s",b+i);}
// r: start residue mod 8^j, w: exact state after j letters from start r, last: previous letter was A
static void dfs(int j,u128 r,u128 w,bool lastA){
  if(j>0){ u128 u = r? r : p8[j]; if(u<best[j]) best[j]=u; }
  if(j==N) return;
  for(int d=0; d<2; d++){
    if(d==0 && lastA) continue;
    int target = d? 7:0;
    int h = (int)(((u128)target + 8 - (w%8)) % 8);     // 9^j = 1 mod 8
    u128 r2 = r + (u128)h*p8[j], w2 = w + (u128)h*p9[j];
    dfs(j+1, r2, (9*w2 + d)/8, d==0);
  }
}
int main(){
  p8[0]=p9[0]=1; for(int i=1;i<=N;i++){p8[i]=p8[i-1]*8;p9[i]=p9[i-1]*9;}
  for(int i=0;i<=N;i++) best[i]=~(u128)0;
  dfs(0,0,0,false);
  for(int n=1;n<=N;n++){printf("%d ",n);pr(best[n]);printf("\n");}
}
