// Test all bounded-diameter extensions of symmetric orbit masks, optionally deleting one pair.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using Bits = bitset<256>;
constexpr int shift0=64;
int k,n,D,goal;
long long total=0,success=0;
map<int,long long> hist;
bool progression(const Bits& b) {
    for (int d=1; (k-1)*d<=D; ++d) {
        Bits x=b;
        for(int i=1; i<k && x.any(); ++i) x &= b>>(i*d);
        if(x.any()) return true;
    }
    return false;
}
void choose(const vector<int>& good, int pos,int need,Bits bits,int lo,int hi) {
    if (need==0) {
        ++success;
        if(success<=8) {
            cout<<"WITNESS";
            for(int i=0;i<256;++i) if(bits.test(i)) cout<<" "<<i-shift0;
            cout<<"\n"<<flush;
        }
        return;
    }
    for(int i=pos;i+need<=int(good.size());++i) {
        int x=good[i];
        if(max(x,hi)-min(x,lo)>D)continue;
        Bits added=bits;added.set(x+shift0);
        if(!progression(added))choose(good,i+1,need-1,added,min(x,lo),max(x,hi));
    }
}
void test(uint64_t mask) {
    ++total;
    Bits b;
    for(int i=1;i<=n/2;++i) if(mask>>(i-1)&1) {
        b.set(i+shift0);b.set(n+1-i+shift0);
    }
    int lo=__builtin_ctzll(mask)+1,hi=n+1-lo;
    Bits forbidden=b;
    for(int d=1;(k-1)*d<=D;++d) {
        array<Bits,10> nodes,prefix;
        prefix[0].set();
        for(int j=0;j<k;++j) {
            nodes[j]=b>>(j*d);
            prefix[j+1]=prefix[j]&nodes[j];
        }
        if(prefix[k].any()) {cerr<<"Invalid core\n";exit(1);}
        Bits tail;tail.set();
        for(int j=k-1;j>=0;--j) {
            forbidden|=(prefix[j]&tail)<<(j*d);
            tail&=nodes[j];
        }
    }
    vector<int> good;
    for(int z=hi-D;z<=lo+D;++z) {
        if(z+shift0<0||z+shift0>=256){cerr<<"Coordinate range\n";exit(1);}
        if(!forbidden.test(z+shift0))good.push_back(z);
    }
    ++hist[good.size()];
    choose(good,0,goal-int(b.count()),b,lo,hi);
}
int main(int argc,char**argv) {
    if(argc!=7)return 2;
    k=atoi(argv[1]);n=atoi(argv[2]);D=atoi(argv[3]);goal=atoi(argv[4]);
    int drop=atoi(argv[5]);if(k<2||k>=10||n/2>63||n+shift0>=256)return 2;
    ifstream in(argv[6]);if(!in)return 2;
    unordered_set<uint64_t> seen;
    uint64_t m;
    while(in>>m) {
        if(!drop){if(!seen.insert(m).second)return 1;test(m);continue;}
        for(uint64_t left=m;left;left&=left-1) {
            auto child=m^(left&-left);
            if(seen.insert(child).second)test(child);
        }
    }
    cout<<"cores "<<total<<" target-size extensions "<<success<<" hist";
    for(auto [z,t]:hist)cout<<" "<<z<<":"<<t;
    cout<<"\n";
}
