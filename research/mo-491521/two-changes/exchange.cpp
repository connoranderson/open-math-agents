#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using I = int64_t;
static int wt(int w) { return __builtin_popcount((unsigned)w); }
static void walsh(std::vector<I>& a) {
  int s = (int)a.size();
  for (int h=1;h<s;h*=2) for(int j=0;j<s;j+=2*h) for (int i=j;i<j+h;i++) {
    I x=a[i], y=a[i+h];
    a[i]=x+y; a[i+h]=x-y;
  }
}
int main(int argc,char**argv) {
  int limit=argc>1?std::atoi(argv[1]):18;
  for (int n=2;n<=limit;n++) {
    int m=n-1, s=1<<m;
    std::vector<std::vector<I>> masks(m+1,std::vector<I>(s));
    for(int k=0;k<=m;k++) {
      for(int t=0;t<s;t++) masks[k][t]=wt(t)<=k;
      walsh(masks[k]);
    }
    for(int d=0;2*d<n;d++) {
      std::vector<I> ball(s,0);
      for(int x=0;x<2*s;x++) if(wt(x)<=d) ball[(x^(x>>1))&(s-1)]++;
      walsh(ball);
      for(int k=0;k<=m;k++) {
        std::vector<I> v(s);
        for(int t=0;t<s;t++)v[t]=ball[t]*masks[k][t];
        walsh(v);
        for(int t=0;t<s;t++) {
          if(v[t]>v[0]) {
            std::printf("parent counterexample n=%d k=%d d=%d t=%d V=%lld V0=%lld\n",n,k,d,t,(long long)(v[t]/s),(long long)(v[0]/s));
            return 0;
          }
          if(wt(t)<=3+(k%2==0))continue;
          bool good=false;
          for(int a=t;a&&!good;a&=a-1) {
            int i=a&-a;
            if(v[t^i]>=v[t])good=true;
            for(int b=a&(a-1);b&&!good;b&=b-1) if(v[t^i^(b&-b)]>=v[t])good=true;
          }
          if(!good) {
            std::printf("exchange counterexample n=%d k=%d d=%d t=%d V=%lld V0=%lld\n",n,k,d,t,(long long)(v[t]/s),(long long)(v[0]/s));
            for(int a=t;a;a&=a-1) {
              int i=a&-a; std::printf("  edge %d: %lld; pairs:", __builtin_ctz(i),(long long)(v[t^i]/s));
              for(int b=a&(a-1);b;b&=b-1)std::printf(" %d=%lld",__builtin_ctz(b&-b),(long long)(v[t^i^(b&-b)]/s));
              std::puts("");
            }
            return 0;
          }
        }
      }
    }
    std::printf("verified n=%d\n",n);std::fflush(stdout);
  }
}
