// Slice a text LRAT trace backwards from its empty clause and write binary LRAT.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
struct Slice { uint64_t start; uint32_t count; };
static int number(const char*& p) {
    while (*p==' ') ++p;
    bool neg=*p=='-'; if(neg) ++p;
    int x=0;
    if(*p<'0'||*p>'9') {cerr<<"Unexpected input near "<<p<<'\n'; exit(2);}
    while (*p>='0' && *p<='9') x=10*x+*p++-'0';
    return neg?-x:x;
}
static void binary(ofstream& output,int x){
    uint32_t code=2*uint32_t(abs(x))+(x<0);
    while(code>=128){output.put(char((code&127)|128)); code>>=7;}
    output.put(char(code));
}
int main(int argc,char** argv){
    if(argc!=3)return 2;
    ifstream input(argv[1]);
    vector<uint32_t> dependencies;
    vector<Slice> slices;
    string line; int root=0, firstId=0;
    while(getline(input,line)){
        const char* p=line.c_str();int id=number(p);while(*p==' ')++p;
        if(*p=='d') continue;
        if(!firstId)firstId=id;
        bool empty=*p=='0'; int x;
        while(number(p)!=0){}
        auto start=dependencies.size();
        while((x=number(p))!=0) dependencies.push_back(abs(x));
        if(slices.size()<=unsigned(id))slices.resize(id+1);
        slices[id]={start,uint32_t(dependencies.size()-start)};
        if(empty){root=id;break;}
    }
    if(!root){cerr<<"No empty clause\n";return 1;}
    vector<bool> used(root+1);
    used[root]=true;
    for(int i=root;i>0;--i)if(used[i]){
        Slice s=slices[i]; for(uint64_t j=s.start;j<s.start+s.count;++j)used.at(dependencies[j])=true;
    }
    dependencies.clear();dependencies.shrink_to_fit();slices.clear();slices.shrink_to_fit();
    input.clear();input.seekg(0);ofstream output(argv[2],ios::binary);
    vector<int> remap(root+1); int next=0;
    for(int i=1;i<=root;++i)if(i<firstId || used[i])remap[i]=++next;
    int n=0;
    while(getline(input,line)){
        const char* p=line.c_str();int id=number(p);while(*p==' ')++p;
        if(*p=='d'){
            ++p;bool started=false;int v;
            while((v=number(p))!=0)if(v<=root&&remap[v]){
                if(!started)output.put('d');started=true;binary(output,remap[v]);
            }
            if(started)binary(output,0);
        }else if(id<=root&&used[id]){
            output.put('a');binary(output,remap.at(id));
            for(int part=0;part<2;++part){int x;do{x=number(p);int val=x;if(part&&x)val=(x<0?-1:1)*remap.at(abs(x));binary(output,val);}while(x!=0);}
            ++n; if(id==root)break;
        }
    }
    cout<<"Kept "<<n<<" derived clauses out of "<<root<<" identifiers\n";
}
