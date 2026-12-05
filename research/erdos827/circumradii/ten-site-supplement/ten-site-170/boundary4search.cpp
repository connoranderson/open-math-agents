#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
constexpr int M=10;
using Face=array<int,3>;
bool bd(int i,int j){if(i>j)swap(i,j);return j<4 && (j==i+1 || (i==0&&j==3));}
struct DS {
 int p[96],s[96];
 DS(){for(int i=0;i<96;i++){p[i]=i;s[i]=1;}}
 int root(int i){if(i==p[i])return i;int a=p[i],r=root(a);s[i]*=s[a];return p[i]=r;}
 bool opp(int a,int b){int i=root(a),j=root(b);if(i==j)return s[a]==-s[b];p[j]=i;s[j]=-s[a]*s[b];return true;}
};
struct St {
 vector<Face> f;
 int p[M][M]={},c[M][M]={};
 int n=0, maxN;
 DS dirs;
 bool add(Face q) {
  sort(q.begin(),q.end());int j=f.size();
  for(int i=0;i<3;i++)for(int h=0;h<i;h++){
   int a=q[h],b=q[i];if(c[a][b]>=2 || (bd(a,b)&&c[a][b]>=1))return false;
   if(c[a][b]==1){
    int k=p[a][b];Face prev=f[k];if(prev==q)return false;
    int A=find(prev.begin(),prev.end(),a)-prev.begin(),B=find(prev.begin(),prev.end(),b)-prev.begin();
    if(!dirs.opp(3*j+h,3*k+B)||!dirs.opp(3*j+i,3*k+A))return false;
   }else p[a][b]=j;
   c[a][b]++;
  }
  n=max(n, q[2]+1);f.push_back(q);int i=0;
  int plus[96]={},minus[96]={};
  for(auto r:f){
   int roots[3];
   for(int a=0;a<3;a++){
    int k=3*i+a,l=dirs.root(k);roots[a]=l;int *sign=dirs.s[k]>0?plus:minus;
    if(sign[l]&(1<<r[a]))return false;sign[l]|=1<<r[a];
   }
   for(int a=0;a<3;a++)for(int b=0;b<a;b++)if(roots[a]==roots[b] && (!bd(r[a],r[b])||dirs.s[3*i+a]==dirs.s[3*i+b]))return false;
   i++;
  }
  // Three monochromatic faces of a quartet force an entire tetrahedron component.
  if(j>0){
   for(int v=0;v<n;v++)if(find(q.begin(),q.end(),v)==q.end()){
    int d=0;
    for(int a=0;a<3;a++)for(int b=0;b<a;b++){
     int x=min(q[a],q[b]),y=max(q[a],q[b]);
     if(c[x][y]>1){int k=p[x][y];auto z=f[k];if(k!=j&&find(z.begin(),z.end(),v)!=z.end()) d++;}
    }
    if(d>=2)return false;
   }
  }
  return true;
 }
};
long long nodes=0,ends=0,stop=0;
void dfs(St &s){
 nodes++;
 if(nodes%1000000==0){fprintf(stderr,"nodes %lld ends %lld\n",nodes,ends);fflush(stderr);}
 if(stop&&nodes>=stop)exit(2);
 vector<Face> opts;bool have=false;
 for(int a=0;a<s.n;a++)for(int b=a+1;b<s.n;b++)if(s.c[a][b]==1 && !bd(a,b)){
  // Choose the open edge with minimum number of structurally possible candidates.
  vector<Face> loc;
  for(int v=0;v<min(s.maxN,s.n+1);v++)if(v!=a&&v!=b){
   int i=min(a,v),j=max(a,v),k=min(b,v),l=max(b,v);
   if(s.c[i][j]==2||s.c[k][l]==2||(bd(i,j)&&s.c[i][j])||(bd(k,l)&&s.c[k][l]))continue;
   auto prev=s.f[s.p[a][b]];if(find(prev.begin(),prev.end(),v)!=prev.end())continue;
   // If c,d both lie on a face with either endpoint a or b, three faces of a
   // tetrahedron would be monochromatic, so its component is already handled.
   int w=prev[0]+prev[1]+prev[2]-a-b;bool invalid=false;
   for(auto z:s.f){
    if(find(z.begin(),z.end(),v)!=z.end()&&find(z.begin(),z.end(),w)!=z.end()&&
      (find(z.begin(),z.end(),a)!=z.end()||find(z.begin(),z.end(),b)!=z.end())){invalid=true;break;}
   }
   if(!invalid)loc.push_back({a,b,v});
  }
  if(loc.empty())return;
  if(!have||loc.size()<opts.size()){opts.swap(loc);have=true;}
 }
 if(!have){ends++;for(auto q:s.f)printf("%d%d%d ",q[0],q[1],q[2]);printf("\n");fflush(stdout);return;}
 for(auto q:opts){St t=s;if(t.add(q))dfs(t);}
}
int main(int argc,char**argv){
 St s;s.maxN=argc>1?atoi(argv[1]):10;stop=argc>2?atoll(argv[2]):0;
 // The edge-connected component of any non-tetrahedral closed color contains these four faces.
 for(int extra:{2,4}){St r=s;r.n=4;assert(r.add(Face{0,1,extra}));dfs(r);}fprintf(stderr,"complete n %d nodes %lld ends %lld\n",s.maxN,nodes,ends);
}
