/* Vertex enumeration for the max-hit strip (vertical half-width 1/2) on doubles.
   Lines through (U_i, E_i - 1/2) and (U_j, E_j + e/2), e in {-1,+1}. Counts definite hits
   (|res| <= 1/2 - tol) and possible hits (|res| <= 1/2 + tol). Prints max definite, max possible,
   and the number of candidate lines whose possible count exceeds the max definite. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "r"); int n; if (fscanf(f, "%d", &n) != 1) return 1;
  double *U = malloc(n*sizeof(double)), *E = malloc(n*sizeof(double));
  for (int i = 0; i < n; i++) if (fscanf(f, "%lf %lf", &U[i], &E[i]) != 2) return 1;
  const double tol = 1e-7; int bestDef = 0, bestPos = 0; long amb = 0; double minGap = 1e9;
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (i != j) {
    double g = fabs(U[j]-U[i]); if (g < minGap) minGap = g;
    for (int e = -1; e <= 1; e += 2) {
      double s = ((E[j] + 0.5*e) - (E[i] - 0.5)) / (U[j]-U[i]);
      double b = (E[i] - 0.5) - s*U[i];
      int def = 0, pos = 0;
      for (int k = 0; k < n; k++) {
        double res = fabs(E[k] - s*U[k] - b);
        if (k == i || k == j) { def++; pos++; continue; }
        if (res <= 0.5 - tol) def++;
        if (res <= 0.5 + tol) pos++;
      }
      if (def > bestDef) bestDef = def;
      if (pos > bestPos) bestPos = pos;
    }
  }
  /* second pass: count ambiguous lines that could beat bestDef */
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (i != j) for (int e = -1; e <= 1; e += 2) {
      double s = ((E[j] + 0.5*e) - (E[i] - 0.5)) / (U[j]-U[i]);
      double b = (E[i] - 0.5) - s*U[i]; int pos = 0;
      for (int k = 0; k < n; k++) { double res = fabs(E[k] - s*U[k] - b); if (k == i || k == j || res <= 0.5 + tol) pos++; }
      if (pos > bestDef) amb++;
  }
  printf("max definite hits %d\nmax possible hits %d\nlines possibly above max %ld\nmin U gap %.3g\n", bestDef, bestPos, amb, minGap);
  return 0;
}
