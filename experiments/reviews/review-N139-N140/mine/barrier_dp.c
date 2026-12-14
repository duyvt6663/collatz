/* Exact DP for N139's two-sided barrier lemma with Bernoulli(q) letters.
   For each k and r: a = 12 + r/8, survive means S_j = A_j - q j >= -a - 4 log2(1+min(j,k-j)) for 1<=j<=k.
   Prints: P(survive), max_u P(S_k=u, survive) k^1.5 / ((1+a)(1+a+u+)), and the count ratio
   sum_u P 2^(-lambda u) k^1.5 / ((1+r)^2 2^(lambda r/8)) (surviving words / N139's bound, constants dropped). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(int argc, char **argv){
  const double q = log(2.0)/log(3.0);
  const double lam = log2(q/(1-q));
  long ks[] = {480, 1920, 7680, 30720, 122880, 491520, 1966080};
  int rs[] = {0, 16, 48};
  int nk = argc > 1 ? atoi(argv[1]) : 5, nr = argc > 2 ? atoi(argv[2]) : 3;
  printf("%7s %3s %12s %12s %14s %12s\n","k","r","P(survive)","two-sided","count/bound","sqrt(k)P/(1+a)"); fflush(stdout);
  for (int ki=0; ki<nk; ki++) for (int ri=0; ri<nr; ri++){
    long k = ks[ki]; int r = rs[ri]; double a = 12 + r/8.0;
    double W = 10*sqrt(q*(1-q)*k) + 60;          /* upper cut: mass beyond 10 sd is < 1e-22 */
    double *p = calloc(k+2, sizeof(double)), *np_ = calloc(k+2, sizeof(double));
    long lo = 0, hi = 0; p[0] = 1;
    for (long j=1; j<=k; j++){
      long m = j < k-j ? j : k-j;
      double bar = -a - 4*log2(1.0+m);
      long nlo = (long)ceil(q*j + bar - 1e-12); if (nlo < 0) nlo = 0;
      long nhi = (long)floor(q*j + W); if (nhi > j) nhi = j;
      for (long A=nlo; A<=nhi; A++){
        double v = 0;
        if (A>=lo && A<=hi) v += p[A]*(1-q);
        if (A-1>=lo && A-1<=hi) v += p[A-1]*q;
        np_[A] = v;
      }
      for (long A=lo; A<=hi; A++) if (A<nlo || A>nhi) p[A]=0;
      for (long A=nlo; A<=nhi; A++){ p[A]=np_[A]; np_[A]=0; }
      lo = nlo; hi = nhi;
    }
    double surv=0, two=0, cnt=0;
    for (long A=lo; A<=hi; A++){
      double u = A - q*k; surv += p[A];
      double t = p[A]*pow(k,1.5)/((1+a)*(1+a+(u>0?u:0)));
      if (t>two) two=t;
      cnt += p[A]*pow(2.0,-lam*u);
    }
    cnt *= pow(k,1.5)/((1+r)*(1+r)*pow(2.0,lam*r/8));
    printf("%7ld %3d %12.6f %12.5f %14.3f %12.5f\n", k, r, surv, two, cnt, sqrt((double)k)*surv/(1+a)); fflush(stdout);
    free(p); free(np_);
  }
  return 0;
}
