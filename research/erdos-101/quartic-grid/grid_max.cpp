// Exact maximum number of four-point lines on one quartic sampled at 0,...,n-1.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>

struct Maximum {
  int count=0, sum=0, squares=0;
};

int main(int argc, char** argv) {
  if (argc != 2) return 1;
  int H=std::atoi(argv[1]);
  if (H<3 || H>4000) return 1;
  std::vector<Maximum> best(H+1);
  std::vector<int> counts(4*H*H+1), squares(H+1);
  for (int i=0;i<=H;++i) squares[i]=i*i;
  // With the sum S fixed, only the sum of squares is still required.
  // Visit d in increasing order to retain answers for all shorter intervals.
  for (int S=6;S<=4*H-6;++S) {
    std::fill(counts.begin(),counts.end(),0);
    for (int d=std::max(3,(S+9)/4);d<=std::min(H,S-3);++d) {
      int remaining=S-d;
      int start_a=std::max(0,remaining-(2*d-3));
      int end_a=(remaining-3)/3;
      for (int a=start_a;a<=end_a;++a) {
        int pair=remaining-a;
        int start_b=std::max(a+1,pair-d+1);
        int end_b=(pair-1)/2;
        const int fixed=squares[a]+squares[d];
        for (int b=start_b;b<=end_b;++b) {
          int c=pair-b;
          int Q=fixed+squares[b]+squares[c];
          int lines=++counts[Q];
          if (lines>best[d].count) best[d]={lines,S,Q};
        }
      }
    }
  }
  std::cout << "n,lines,sum,sum_squares\n";
  for (int h=0;h<=H;++h) {
    if (h && best[h-1].count>=best[h].count) best[h]=best[h-1];
    std::cout<<h+1<<','<<best[h].count<<','<<best[h].sum<<','<<best[h].squares<<'\n';
  }
}
