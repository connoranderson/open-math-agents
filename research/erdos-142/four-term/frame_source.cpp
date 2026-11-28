// Emit record-aligned 1 MiB frames for the verified LRAT block reader.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <vector>
int main(int argc,char **argv) {
    if (argc<2 || argc>4) return 2;
    FILE* in=std::fopen(argv[1],"rb"); if (!in) return 1;
    if (argc>2 && fseeko(in,std::strtoll(argv[2],nullptr,10),SEEK_SET)) return 1;
    std::uint64_t limit=argc>3?std::strtoull(argv[3],nullptr,10):std::numeric_limits<std::uint64_t>::max();
    std::vector<unsigned char> frame; frame.reserve(2<<20); std::size_t lists=0;
    auto emit=[&](){unsigned n=frame.size();unsigned char size[4]{};for(int j=0;j<4;j++)size[j]=n>>(8*j);
        if (fwrite(size,1,4,stdout)!=4 || fwrite(frame.data(),1,frame.size(),stdout)!=frame.size())std::exit(1);frame.clear();};
    std::array<unsigned char,1<<16> buffer{};
    while(limit){auto count=std::fread(buffer.data(),1,std::min<std::uint64_t>(buffer.size(),limit),in);
        if(!count)break;limit-=count;std::size_t i=0;
        while(i<count){if(lists==0){char k=buffer[i++];if(k!='a' && k!='d')return 1;frame.push_back(k);lists=k=='a'?2:1;}
            auto *zero=static_cast<unsigned char*>(std::memchr(buffer.data()+i,0,count-i));
            std::size_t end=zero?zero-buffer.data()+1:count;
            frame.insert(frame.end(),buffer.data()+i,buffer.data()+end);i=end;
            if(zero && --lists==0 && frame.size()>=1<<20)emit();
        }
    }
    if (std::ferror(in)||lists || (argc>3 && limit))return 1;
    if (!frame.empty())emit();
    return (std::fflush(stdout)||std::ferror(stdout))?1:0;
}
