#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using I=int64_t;
static int wt(int a){return __builtin_popcount((unsigned)a);}
static void walsh(std::vector<I>& a){
  const int n=(int)a.size();
  for(int h=1;h<n;h*=2)for(int j=0;j<n;j+=2*h)for(int i=j;i<j+h;i++){
    I x=a[i],y=a[i+h]; a[i]=x+y; a[i+h]=x-y;
  }
}
static I sums(int n,int r,int w){
  I term=1,prev=0,total=1;
  for(int j=0;j<r;j++){
    I next=((n-2*w)*term-(n-j+1)*prev)/(j+1);
    prev=term;term=next;total+=term;
  }return total;
}
int main(int argc,char**argv){
  int start=std::atoi(argv[1]),stop=std::atoi(argv[2]);
  for(int n=start;n<=stop;n++){
    int m=n-1,size=1<<m;
    std::vector<unsigned char> width(size),boundary(size);
    for(int i=0;i<size;i++){width[i]=wt(i);boundary[i]=wt(i^(i<<1));}
    I inspected=0,noSingle=0,noLocal=0,noPair=0;int maxDeficit=0;
    std::vector<I> v(size);
    for(int k=0;k<=m;k++)for(int d=0;2*d<n;d++){
      I table[32][32]={};
      for(int i=0;i<=m;i++)for(int j=0;j<=n;j+=2)table[i][j]=sums(m,k,i)*sums(n,d,j);
      for(int i=0;i<size;i++)v[i]=table[width[i]][boundary[i]];
      walsh(v);
      for(int t=0;t<size;t++){
        if(v[t]>v[0]){std::printf("PARENT %d %d %d %d\n",n,k,d,t);return 0;}
        if(width[t]<=3+(k%2==0))continue;
        inspected++;
        bool singles=false,locals=false,pairs=false;
        for(int a=t;a;a&=a-1){
          int i=a&-a, b=a&(a-1);
          if(v[t^i]>=v[t])singles=true;
          if(b && v[t^i^(b&-b)]>=v[t])locals=true;
          if(singles&&locals)break;
        }
        if(!singles)noSingle++;
        if(!locals && !singles){
          if(noLocal<12) std::printf("nonlocal n=%d k=%d d=%d jumps=%d mask=%x V=%lld\n",n,k,d,(int)width[t],t,(long long)(v[t]/size));
          noLocal++;
        }
        if(singles||locals)continue;
        I best=0;
        for(int a=t;a&&!pairs;a&=a-1)for(int b=a&(a-1);b&&!pairs;b&=b-1){
          best=std::max(best,v[t^(a&-a)^(b&-b)]);if(best>=v[t])pairs=true;
        }
        if(!pairs){
          noPair++;maxDeficit=std::max(maxDeficit,(int)((v[t]-best)/size));
          std::printf("EXCHANGE n=%d k=%d d=%d t=%d V=%lld maxpair=%lld\n",n,k,d,t,(long long)(v[t]/size),(long long)(best/size));
          return 0;
        }
      }
    }
    std::printf("n=%d inspected=%lld no-single=%lld neither-single-nor-consecutive=%lld no-move=%lld\n",n,(long long)inspected,(long long)noSingle,(long long)noLocal,(long long)noPair);std::fflush(stdout);
  }
}
