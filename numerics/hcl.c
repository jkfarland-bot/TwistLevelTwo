// h(D) for negative discriminant D by counting reduced primitive forms. usage: hcl D1 D2 ... (prints h per line)
#include <stdio.h>
#include <stdlib.h>
long g(long a,long b){ if(a<0)a=-a; if(b<0)b=-b; while(b){long t=a%b;a=b;b=t;} return a;}
int main(int c,char**v){ for(int i=1;i<c;i++){ long D=atol(v[i]),n=0,N=-D;
  for(long a=1;3*a*a<=N;a++) for(long b=-a+1;b<=a;b++){ if((b*b+N)%(4*a)) continue; long cc=(b*b+N)/(4*a);
    if(cc<a) continue; if(b<0&&cc==a) continue; if(g(g(a,b),cc)!=1) continue; n++; }
  printf("%ld\n",n);} return 0;}
