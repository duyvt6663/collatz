// Independent check of N240's finite part, written by the referee.
// Simulates EVERY start 3 <= x <= LIMIT (shortcut map) until its first actual descent
// (x_j < x) and, along the way, tracks the pure multiplier 3^r/2^j exactly (via the
// largest r with 3^r < 2^j, computed with exact big-integer comparison in Python and
// passed in as a table).  Reports: any start whose pure multiplier drops below one
// strictly before the descent date while x_j >= x (a "survived drop"), any descent
// before the drop (impossible for 3x+1), and the largest first-descent date.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <pthread.h>
typedef unsigned __int128 u128;
#define MAXJ 4096
static int maxr[MAXJ+1];           // largest r with 3^r < 2^j
static uint64_t LIMIT;
static int NT;
typedef struct { int id; uint64_t followed, survived, early, maxj_x; int maxj; } R;
static void *work(void *arg){
  R *o = (R*)arg;
  // x = 2 handled separately. Only x = 3 mod 4 needs following: x even drops and descends
  // at step 1; x = 1 mod 4 (x>1) has multiplier 3/2, 3/4 and value (3x+1)/2 >= x, (3x+1)/4 < x.
  for (uint64_t x = 3 + 4*(uint64_t)o->id; x <= LIMIT; x += 4*(uint64_t)NT){
    u128 y = x; int j = 0, r = 0;
    for(;;){
      if (y & 1){ y = (3*y+1)>>1; r++; } else y >>= 1;
      j++;
      if (j > MAXJ){ fprintf(stderr,"too long %llu\n",(unsigned long long)x); exit(2); }
      int drop = (r <= maxr[j]);          // 3^r < 2^j
      int desc = (y < x);
      if (drop && !desc){ o->survived++; fprintf(stderr,"SURVIVED DROP x=%llu j=%d\n",(unsigned long long)x,j); }
      if (desc && !drop){ o->early++; fprintf(stderr,"DESCENT BEFORE DROP x=%llu j=%d\n",(unsigned long long)x,j); }
      if (drop || desc) break;
    }
    o->followed++;
    if (j > o->maxj){ o->maxj = j; o->maxj_x = x; }
  }
  return 0;
}
int main(int argc, char **argv){
  LIMIT = strtoull(argv[1],0,10); NT = atoi(argv[2]);
  FILE *f = fopen(argv[3],"r"); for (int j=0;j<=MAXJ;j++) if (fscanf(f,"%d",&maxr[j])!=1) return 3; fclose(f);
  pthread_t th[64]; R res[64];
  for (int i=0;i<NT;i++){ res[i]=(R){i,0,0,0,0,0}; pthread_create(&th[i],0,work,&res[i]); }
  uint64_t fol=0,sur=0,ear=0,mx=0; int mj=0;
  for (int i=0;i<NT;i++){ pthread_join(th[i],0); fol+=res[i].followed; sur+=res[i].survived; ear+=res[i].early; if(res[i].maxj>mj){mj=res[i].maxj; mx=res[i].maxj_x;} }
  printf("limit %llu followed(x=3 mod 4) %llu survived_drops %llu descents_before_drop %llu max_first_event_step %d at x=%llu\n",
    (unsigned long long)LIMIT,(unsigned long long)fol,(unsigned long long)sur,(unsigned long long)ear,mj,(unsigned long long)mx);
  return 0;
}
