// For every prime p = 3 mod 4, 7 <= p < N: print p, Re tw(p), Im tw(p), h(-p), with
// tw(p) = sum_{0<n<p} (n/p) i^{floor(n^2/p)} and h(-p) = -(1/p) sum_{0<a<p} a (a/p) (Dirichlet, p > 3).
// usage: tt N
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc, char **argv) {
  long N = argc > 1 ? atol(argv[1]) : 300000;
  char *comp = calloc(N, 1); signed char *L = malloc(N);
  for (long i = 2; i * i < N; i++) if (!comp[i]) for (long j = i * i; j < N; j += i) comp[j] = 1;
  for (long p = 7; p < N; p++) {
    if (comp[p] || p % 4 != 3) continue;
    memset(L, -1, p); L[0] = 0;
    for (long n = 1; n < p; n++) L[n * n % p] = 1;
    long re = 0, im = 0, s = 0;
    for (long n = 1; n < p; n++) {
      long k = (n * n / p) % 4, l = L[n];
      if (k == 0) re += l; else if (k == 1) im += l; else if (k == 2) re -= l; else im -= l;
      s += n * l;
    }
    printf("%ld %ld %ld %ld\n", p, re, im, -s / p);
  }
  return 0;
}
