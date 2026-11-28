// Find a diameter-D progression-free set of size at least K with exactly P
// representations of a given sum as a strict unordered pair. H=0 selects an
// integer center and H=1 a half-integer center. Coordinates are doubled.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using PairBits = unsigned __int128;
using Candidates = std::bitset<256>;
using Graph = std::array<PairBits,128>;
static Graph conflict{}, after[128]{};
static Candidates incompatible[128][128], inside[128];
static std::vector<int> chosen,points;
static uint64_t nodes,pruned,leaves,tested;
static int D,H,K,P,m,q;
static PairBits bit(int i){return PairBits(1)<<i;}
static int first(PairBits x){
    uint64_t lo=uint64_t(x);
    return lo?std::countr_zero(lo):64+std::countr_zero(uint64_t(x>>64));
}
static int pop(PairBits x){return std::popcount(uint64_t(x))+std::popcount(uint64_t(x>>64));}
static int radius(int i){return 2*(i+1)-H;}
static void exclude(Candidates& S,int v){
    unsigned a=std::abs(v);
    if(a && int(a%2)==H && (a+H)/2<=256)S.set((a+H)/2-1);
}
static bool admissible(int x) {
    for(int a:points) {
        if(std::abs(x-a)>2*D)return false;
        for(int b:points)if(a!=b&&(2*x==a+b||2*a==x+b))return false;
    }
    return true;
}
static bool singletons(std::vector<int> const& V,int start,int need){
    if(!need)return true;
    for(int i=start;i+need<=int(V.size());i++){
        int v=radius(V[i]);
        for(int sign:{1,-1}){
            int x=sign*v;
            if(!admissible(x))continue;
            points.push_back(x);
            if(singletons(V,i+1,need-1))return true;
            points.pop_back();
            if(need==q)break; // the core and the ambient diameter test are reflection invariant.
        }
    }
    return false;
}
static bool visit(PairBits avail,const Graph& G,Candidates singles,int need) {
    ++nodes;
    if(int(singles.count())<q+need){++pruned;return false;}
    if(!need){
        ++leaves;
        std::vector<int> V;
        for(int i=0;i<D+1;i++)if(singles[i])V.push_back(i);
        points.clear();for(int v:chosen){points.push_back(radius(v));points.push_back(-radius(v));}
        ++tested;
        if(!singletons(V,0,q))return false;
        std::sort(points.begin(),points.end());
        std::cout<<"TARGET";for(int x:points)std::cout<<' '<<(x-points.front())/2+1;
        std::cout<<"\ncenter_sum "<<2-points.front()<<std::endl;
        return true;
    }
    if(pop(avail)<need)return false;
    std::array<unsigned,128> order,bound;
    unsigned ix=0,colors=0;
    for(auto todo=avail;todo;){
        ++colors;
        for(auto group=todo;group;){
            int v=first(group);order[ix]=v;bound[ix++]=colors;
            todo^=bit(v);group=group&G[v]&todo;
        }
    }
    for(int j=int(ix)-1;j>=0&&int(bound[j])>=need;--j){
        int v=order[j];avail^=bit(v);
        PairBits next=avail&~G[v];
        if(pop(next)<need-1)continue;
        Candidates S=singles&inside[v];
        Candidates banned=incompatible[v][v];
        for(int w:chosen)banned|=incompatible[v][w];
        S&=~banned;
        if(int(S.count())<q+need-1){++pruned;continue;}
        Graph newG;
        for(auto rest=next;rest;rest&=rest-1){
            int w=first(rest);newG[w]=G[w]|after[v][w];
        }
        chosen.push_back(v);
        if(visit(next,newG,S,need-1))return true;
        chosen.pop_back();
    }
    return false;
}
int main(int argc,char**argv) {
    if(argc!=5)return 2;
    D=std::stoi(argv[1]);H=std::stoi(argv[2]);P=std::stoi(argv[3]);K=std::stoi(argv[4]);q=K-2*P;
    if(D<1||D>254||H<0||H>1||P<1||q<0)return 2;
    m=(D+H)/2;
    if(P>m)return 2;
    for(int v=0;v<m;v++){
        for(int i=0;i<=D;i++)if(radius(v)+radius(i)<=2*D)inside[v].set(i);
        for(int w=0;w<m;w++){
            auto& mask=incompatible[v][w];if(v==w)mask.set(v);
            for(int x:{radius(v),-radius(v)})for(int y:{radius(w),-radius(w)}){
                if(x==y)continue;
                exclude(mask,2*x-y);exclude(mask,2*y-x);
                if((x+y)%2==0)exclude(mask,(x+y)/2);
            }
        }
    }
    // Enumerate the actual APs in the centered diameter-D interval to generate
    // the graph on reflection orbits, independently of the single-point masks.
    int n=2*m+1-H;
    auto orbit=[n](int x){return std::abs(2*x-(n-1));};
    for(int v=0;v<n;v++)for(int d=1;v+2*d<n;d++){
        std::array<int,3> t{orbit(v),orbit(v+d),orbit(v+2*d)};
        if(std::find(t.begin(),t.end(),0)!=t.end())continue;
        for(auto& x:t)x=(x+H)/2-1;
        std::sort(t.begin(),t.end());
        if(t[0]==t[1]||t[1]==t[2]){
            conflict[t[0]]|=bit(t[2]);conflict[t[2]]|=bit(t[0]);
        }else{
            do{after[t[0]][t[1]]|=bit(t[2]);}while(std::next_permutation(t.begin(),t.end()));
        }
    }
    Candidates universe;
    for(int i=0;i<=D;i++)universe.set(i);
    bool ok=visit(bit(m)-1,conflict,universe,P);
    std::cout<<(ok?"SAT":"UNSAT")<<" nodes="<<nodes<<" blocked="<<pruned<<" leaves="<<leaves<<'\n';
    return ok?10:0;
}
