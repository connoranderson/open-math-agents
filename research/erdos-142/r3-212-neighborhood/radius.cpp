// Exact near-witness search for a single addition. A new point forces a
// vertex cover of the graph of its obstructing pairs among old points.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using M=uint64_t;
using Set=std::vector<int>;
struct Point {int v,cost;std::vector<M> covers;};
static int n,r,k,goal,span,shift;
static Set A,X,available;
static uint64_t subsets=0,unions=0;
static std::vector<Point> V;
static std::vector<std::vector<M>> forced;
static bool ap(int a,int b,int c){return a!=b&&b!=c&&a!=c&&(a+b==2*c||a+c==2*b||b+c==2*a);}
static void minimize(std::vector<M>& v){
 std::sort(v.begin(),v.end(),[](M a,M b){int u=std::popcount(a),w=std::popcount(b);return u==w?a<b:u<w;});
 v.erase(std::unique(v.begin(),v.end()),v.end());
 std::vector<M> kept;
 for(M a:v){
   bool skip=false;int weight=std::popcount(a);
   for(M b:kept){if(std::popcount(b)==weight)break;if((b&a)==b){skip=true;break;}}
   if(!skip)kept.push_back(a);
 }
 v.swap(kept);
}
static bool compatible(int x){
 for(int a:X)if(std::abs(a-x)>span)return false;
 for(int a:X)for(int b:X)if(ap(x,a,b))return false;
 return true;
}
static bool search(const std::vector<M>& states,const Set& choices){
 ++subsets;
 for(size_t j=0;j<choices.size();j++){
   const Point& p=V[choices[j]];int x=p.v;
   if(!compatible(x))continue;
   M must=0;for(int y:X)must|=forced[x][y];
   std::vector<M> update;
   for(M s:states){
     M d=s|must;
     if(std::popcount(d)>r)continue;
     for(M h:p.covers){
       ++unions;M total=h|d;
       int z=std::popcount(total);
       if(z>r||int(X.size()+choices.size()-j)<z+goal)continue;
       if(int(X.size())+1>=z+goal){
         Set found=X;found.push_back(x);
         for(int i=0;i<k;i++)if(!(total>>i&1))found.push_back(A[i]);
         std::sort(found.begin(),found.end());
         for(int a:found)for(int b:found)for(int c:found)if(ap(a,b,c))std::abort();
         std::cout<<"TARGET "<<found.size();for(int a:found)std::cout<<' '<<a-shift;std::cout<<std::endl;
         return true;
       }
       update.push_back(total);
     }
   }
   if(update.empty())continue;
   minimize(update);X.push_back(x);
   Set next(choices.begin()+j+1,choices.end());
   if(search(update,next))return true;
   X.pop_back();
 }
 return false;
}
int main(int argc,char**argv){
 if(argc!=4&&argc!=5)return 2;
 n=std::stoi(argv[1]);r=std::stoi(argv[2]);goal=std::stoi(argv[3]);
 span=argc==5?std::stoi(argv[4]):n-1;
 for(int x;std::cin>>x;)A.push_back(x);
 k=A.size();
 if(n>512||k>=64||k<1||r<0||r>=k||goal<1||span<0||span>511)return 2;
 std::sort(A.begin(),A.end());
 if(A.front()<1||A.back()>n||std::unique(A.begin(),A.end())!=A.end())return 2;
 for(int a:A)for(int b:A)for(int c:A)if(ap(a,b,c))return 2;
 if(A.back()-A.front()>span)return 2;
 int lo=1,hi=n;
 if(argc==5){
   lo=A[k-1-r]-span;hi=A[r]+span;
   shift=1-std::min(A.front(),lo);
   lo+=shift;hi+=shift;for(int& a:A)a+=shift;
   n=std::max(hi,A.back());
 }
 forced.assign(n+1,std::vector<M>(n+1));
 for(int x=lo;x<=hi;x++)if(!std::binary_search(A.begin(),A.end(),x)){
   std::vector<M> edges;
   for(int i=0;i<k;i++)for(int j=0;j<i;j++)if(ap(A[i],A[j],x))edges.push_back((1ULL<<i)|(1ULL<<j));
   std::vector<M> covers;
   auto rec=[&](auto&& self,M d)->void{
     auto it=std::find_if(edges.begin(),edges.end(),[&](M e){return !(d&e);});
     if(it==edges.end()){covers.push_back(d);return;}
     if(std::popcount(d)>=r)return;
     for(M e=*it;e;e&=e-1)self(self,d|(e&-e));
   };
   M distant=0;
   for(int i=0;i<k;i++)if(std::abs(x-A[i])>span)distant|=1ULL<<i;
   if(std::popcount(distant)<=r)rec(rec,distant);
   if(covers.empty())continue;
   minimize(covers);V.push_back({x,std::popcount(covers[0]),std::move(covers)});
 }
 for(auto&p:V)for(auto&q:V)for(int i=0;i<k;i++)if(ap(p.v,q.v,A[i]))forced[p.v][q.v]|=1ULL<<i;
 std::sort(V.begin(),V.end(),[](const Point&p,const Point&q){return p.cost>q.cost;});
 Set ids;int total=0;for(int i=0;i<int(V.size());i++){ids.push_back(i);total+=V[i].covers.size();}
 std::cerr<<"candidates="<<V.size()<<" minimal_covers="<<total<<std::endl;
 if(search({0},ids))return 10;
 std::cout<<"UNSAT subsets="<<subsets<<" unions="<<unions<<"\n";
}
