// Beyond W73's range: worst frequencies h < 8^K, K = 1..Kmax, for the uniform measure on no-AA words of
// length n ending in B (empty beginning, no appended zeros). theta_i(h) = frac(h*u_i/8^(n-i)) from a
// 128-bit binary expansion (error <= h*2^-128). Prints per K the fewest useful interior centres
// (|theta| >= 1/17, not omitted) and the largest |E e(hX)|.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <complex.h>
typedef unsigned __int128 U;
int main(int argc, char **argv){
  int Kmax = atoi(argv[1]);
  int n = 0; int dist[512]; U F[512];
  unsigned long long hi, lo; int dd;
  while (scanf("%d %llx %llx", &dd, &hi, &lo) == 3){ dist[n] = dd; F[n] = ((U)hi << 64) | lo; n++; }
  double fib[600]; fib[0]=0; fib[1]=1; for(int i=2;i<600;i++) fib[i]=fib[i-1]+fib[i-2];
  printf("n %d\nK  min_useful  min_useful/n  argmin_h  max|E|  -ln|E|/n  argmax_h  longest_small_run_at_argmax\n", n);
  int curK = 1; uint64_t lim = 8;
  int minb = 1<<30; uint64_t argb = 0; double maxE = 0; uint64_t argE = 0;
  uint64_t top = 1; for (int k=0;k<Kmax;k++) top *= 8;
  for (uint64_t h = 1; h < top; h++){
    if (h == lim){
      // report K and reset? keep cumulative (h < 8^K)
      int run=0,best=0; // longest small run for argE
      for (int i=0;i<n-1;i++){ U p = (U)argE * F[i]; double t = (double)(uint64_t)(p>>64) / 18446744073709551616.0; if (t>=0.5) t-=1;
        int om = 0; if (dist[i] <= 21){ uint64_t q=1; for(int r=0;r<dist[i];r++) q*=8; om = (argE % q)==0; }
        if (fabs(t) < 1.0/17 || om) { run++; if(run>best) best=run; } else run=0; }
      printf("%d %d %.3f %llu %.3e %.4f %llu %d\n", curK, minb, (double)minb/n, (unsigned long long)argb, maxE, -log(maxE)/n, (unsigned long long)argE, best);
      fflush(stdout);
      curK++; lim *= 8;
    }
    double complex v0 = 1, v1 = 0; int b = 0;
    for (int i=0;i<n;i++){
      U p = (U)h * F[i];
      double t = (double)(uint64_t)(p >> 64) / 18446744073709551616.0;
      if (t >= 0.5) t -= 1;
      int om = 0;
      if (dist[i] <= 21){ uint64_t q=1; for(int r=0;r<dist[i];r++) q*=8; om = (h % q)==0; }
      if (i>=1 && i<=n-3 && !om && fabs(t) >= 1.0/17) b++;
      double complex ph = cexp(2*M_PI*I*t);
      if (i==0){ v0 = 1; v1 = ph; }
      else if (i==n-1){ v0 = v0 + v1; v1 = 0; }
      else { double complex a = v0 + v1; v1 = v0*ph; v0 = a; }
    }
    double E = cabs(v0+v1)/fib[n+1];   // words of length n ending in B: F(n+1)
    if (b < minb){ minb = b; argb = h; }
    if (E > maxE){ maxE = E; argE = h; }
  }
  { int run=0,best=0;
    for (int i=0;i<n-1;i++){ U p=(U)argE*F[i]; double t=(double)(uint64_t)(p>>64)/18446744073709551616.0; if(t>=0.5)t-=1;
      int om=0; if (dist[i]<=21){uint64_t q=1; for(int r=0;r<dist[i];r++) q*=8; om=(argE%q)==0;}
      if (fabs(t)<1.0/17||om){run++; if(run>best)best=run;} else run=0; }
    printf("%d %d %.3f %llu %.3e %.4f %llu %d\n", curK, minb, (double)minb/n, (unsigned long long)argb, maxE, -log(maxE)/n, (unsigned long long)argE, best); }
  return 0;
}
