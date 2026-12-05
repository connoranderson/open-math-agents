#include <algorithm>
#include <array>
#include <cstdint>
#include <bitset>
#include <set>
#include <map>
#include <cstdio>
#include <vector>
#include <unordered_set>
using namespace std;
using U=unsigned long long;
struct Mask{U a=0,b=0;bool operator<(const Mask& z)const{return a<z.a||(a==z.a&&b<z.b);}bool operator==(const Mask& z)const{return a==z.a&&b==z.b;}void add(int i){if(i<64)a|=1ULL<<i;else b|=1ULL<<(i-64);}bool has(int i)const{return i<64?(a>>i)&1:(b>>(i-64))&1;}bool disjoint(Mask z)const{return !(a&z.a)&&!(b&z.b);}};
struct Hash {size_t operator()(Mask x)const{return x.a*14878461752902543271ULL+x.b*17208489300857160019ULL;}};
using Row=array<int,10>;using F=array<int,3>;
struct Type{int n;vector<F> f;vector<Row> eq;};
#include "b4types.inc"
int fidx[10][10][10],qidx[10][10][10][10],qv[210][4];vector<F> allf;
constexpr int P=2147483647;
int mod(long long x){x%=P;return x<0?x+P:x;}
int inverse(int a){int y=1,z=a;for(int n=P-2;n;n/=2){if(n%2)y=mod((long long)y*z);z=mod((long long)z*z);}return y;}
struct Space {Row row[10]{}; bool has[10]{};
 Row reduce(Row z)const{for(int k=0;k<10;k++)if(z[k]&&has[k]){int v=z[k];for(int i=k;i<10;i++)z[i]=mod(z[i]-(long long)v*row[k][i]);}return z;}
 bool add(Row z){z=reduce(z);for(int k=0;k<10;k++)if(z[k]){int iv=inverse(mod(z[k]));for(int i=k;i<10;i++)row[k][i]=mod((long long)z[i]*iv);has[k]=true;return true;}return false;}
 bool gp()const{
  Row sites[10];for(int i=0;i<10;i++){Row e{};e[i]=1;sites[i]=reduce(e);}
  for(int a=0;a<10;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++){
   long long p=0,q=0;bool done=false;
   for(int j=0;j<10;j++){int u=mod(sites[a][j]-sites[b][j]),v=mod(sites[a][j]-sites[c][j]);
    if(!p&&!q){p=u;q=v;}else if(mod(p*v-q*u)){done=true;break;}}
   if(!done)return false;
  }return true;
 }
};
struct Block {array<U,4> marked{};Mask mask;array<signed char,210> diag;Space sp;int t,ex=0;};
Block make(int t, const array<int,10>& p){const Type &ty=types[t];Block b;b.t=t;b.diag.fill(-1);
 for(auto q:ty.f)b.mask.add(fidx[p[q[0]]][p[q[1]]][p[q[2]]]);
 for(int i=0;i<210;i++){int *x=qv[i],z=0,omit[4]{};
  for(int k=0;k<4;k++){int v[3],j=0;for(int g=0;g<4;g++)if(k!=g)v[j++]=x[g];if(b.mask.has(fidx[v[0]][v[1]][v[2]]))omit[z++]=k;}
  if(z==4){b.diag[i]=6;b.ex+=5;}
  if(z==2){int k=0;for(int a=0;a<4;a++)for(int c=a+1;c<4;c++,k++)if(a!=omit[0]&&a!=omit[1]&&c!=omit[0]&&c!=omit[1])b.diag[i]=k;}
 }
 for(int i=1;i<210;i++)if(b.diag[i]>=0)b.marked[i/64]|=1ULL<<(i%64);
 for(auto r:ty.eq){Row s{};for(int i=0;i<ty.n;i++)s[p[i]]=mod(r[i]);b.sp.add(s);}
 return b;
}
const int ed[6][2]={{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
bool join(const Block&a,const Block&b,int exc,Space &sp){
 int cost=a.ex+b.ex;
 for(int i=0;i<210;i++)if(a.diag[i]>=0&&b.diag[i]>=0){
  if(a.diag[i]+b.diag[i]!=5)return false;
  if(++cost>exc)return false;
 }
 if(cost>exc)return false;sp=a.sp;for(int i=0;i<10;i++)if(b.sp.has[i])sp.add(b.sp.row[i]);
 for(int i=0;i<210;i++)if(a.diag[i]>=0&&b.diag[i]>=0){
  Row r{};const int*x=qv[i];for(int j=0;j<4;j++)r[x[j]]=P-1;for(int j:ed[a.diag[i]])r[x[j]]=1;sp.add(r);
 }
 return sp.gp();
}
int budget=7;vector<Block> cand;vector<int> through[120];long long nodes=0,sols=0;
bool light(const Block&a,const Block&b){if(!a.mask.disjoint(b.mask))return false;for(int k=0;k<4;k++)if(a.marked[k]&b.marked[k])return false;return true;}
bool prop(const Block&a,const Block&b,int exc,Block&d){
 if(!light(a,b))return false;Space sp;if(!join(a,b,exc,sp))return false;
 d=a;d.mask={a.mask.a|b.mask.a,a.mask.b|b.mask.b};d.sp=sp;d.ex+=b.ex;for(int k=0;k<4;k++)d.marked[k]|=b.marked[k];
 for(int i=0;i<210;i++)if(b.diag[i]>=0){if(d.diag[i]>=0){d.ex++;d.diag[i]=7;}else d.diag[i]=b.diag[i];}
 return true;
}
void back(const Block &s,vector<int>&path){
 int nb=1;for(int j:path)nb+=cand[j].t>=5;if(nb>4)return;nodes++;vector<int>small;bool found=false;
 for(int i=0;i<120;i++)if(!s.mask.has(i)){
  vector<int>v;for(int j:through[i])if(light(s,cand[j]))v.push_back(j);
  if(v.empty())return;
  if(!found||v.size()<small.size()){found=true;small.swap(v);}
 }
 if(!found){if(nb!=4)return;sols++;printf("solution ");for(int x:path)printf("%d,",x);printf("\n");return;}
 for(int j:small){Block d;if(prop(s,cand[j],budget,d)){path.push_back(j);back(d,path);path.pop_back();}}
}
int main(int argc,char**argv){
 budget=argc>2?atoi(argv[2]):7;int I=0;for(int a=0;a<10;a++)for(int b=a+1;b<10;b++)for(int c=b+1;c<10;c++){F q={a,b,c};allf.push_back(q);do{fidx[q[0]][q[1]][q[2]]=I;}while(next_permutation(q.begin(),q.end()));I++;}
 I=0;for(int a=0;a<10;a++)for(int b=a+1;b<10;b++)for(int c=b+1;c<10;c++)for(int d=c+1;d<10;d++){int u[4]={a,b,c,d};copy(u,u+4,qv[I++]);}
 array<int,10>p;for(int i=0;i<10;i++)p[i]=i;
 const int first=argc>1?atoi(argv[1]):5;budget=1;Block orig=make(first,p);Row rr{};rr[0]=rr[2]=1;rr[1]=rr[3]=P-1;orig.sp.add(rr);
 for(int t=0;t<(int)types.size();t++){auto ty=types[t];
 if(t==0||t==1||t==2)continue;
 long long pass=0;unordered_set<Mask,Hash>seen;
 do{
 if(t>=5){bool ok=true;for(int a=0;a<4;a++)if(p[a]>=4 || (abs(p[a]-p[(a+1)%4])%2!=1))ok=false;if(!ok)continue;}
 if(!is_sorted(p.begin()+ty.n,p.end()))continue;Mask m;for(auto q:ty.f){int i=fidx[p[q[0]]][p[q[1]]][p[q[2]]];m.add(i);if(orig.mask.has(i))break;}if(!m.disjoint(orig.mask)||!seen.insert(m).second)continue;
 auto b=make(t,p);Space sp;if(light(orig,b)&&join(orig,b,budget,sp)){pass++;int j=cand.size();for(int i=0;i<120;i++)if(b.mask.has(i))through[i].push_back(j);cand.push_back(b);}
 }while(next_permutation(p.begin(),p.end()));
 printf("%d+%d disjoint %zu compatible %lld\n",first,t,seen.size(),pass);fflush(stdout);
 }
 vector<int>path;back(orig,path);if(sols)return 3;printf("initial boundary type %d nodes %lld solutions %lld\n",first,nodes,sols);
}
