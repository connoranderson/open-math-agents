#include <algorithm>
#include <fstream>
#include <iostream>
#include <vector>
int main() {
  std::vector<int> a;
  char ch;
  int x;
  if (!(std::cin >> ch) || ch!='[') return 1;
  while (std::cin >> x) {
    a.push_back(x);
    if (!(std::cin >> ch)) return 1;
    if (ch==']') break;
    if (ch!=',') return 1;
  }
  if (a.size()!=13904 || !std::is_sorted(a.begin(),a.end()) || a.front()!=0 || a.back()!=1455701) return 1;
  std::vector<char> contains(a.back()+1);
  for (int v:a) { if (contains[v]) return 1; contains[v]=1; }
  long long checked=0;
  for (std::size_t j=0; j<a.size(); ++j)
    for (std::size_t i=0; i<j; ++i) {
      int z=2*a[j]-a[i];
      if (z<=a.back() && contains[z]) return 1;
      ++checked;
    }
  std::cout << checked << " unordered pairs checked; no nonconstant three-term progression.\n";
}
