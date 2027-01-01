// A direct reconstruction of sorted frequencies. Only the largest single face is fixed.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;
constexpr int MAXQ=11;
using Frequency = array<int,MAXQ>;
struct Search {
    int q,e,f,t,h;
    vector<pair<int,int>> optional_edges;
    int linked[MAXQ]{};
    bool chosen[1<<MAXQ]{};
    Frequency freq{};
    vector<int> triangles,quads;
    set<Frequency> out;
    uint64_t graphs=0;
    void adjust(int mask,int delta) {
        for (;mask;mask&=mask-1) freq[__builtin_ctz(unsigned(mask))]+=delta;
    }
    void edge(int i,int j,int delta) {
        linked[i]^=1<<j;
        linked[j]^=1<<i;
        freq[i]+=delta;
        freq[j]+=delta;
    }
    void record() {
        auto key=freq;
        sort(key.begin(),key.end());
        out.insert(key);
    }
    void add_four(int k,int need) {
        if(!need){record();return;}
        for(int i=k;i+need<=int(quads.size());++i) {
            adjust(quads[i],1);
            add_four(i+1,need-1);
            adjust(quads[i],-1);
        }
    }
    void complete() {
        if(t<=1){record();return;}
        quads.clear();
        // For each selected abc in increasing order try a largest vertex d>c.
        // The forced face 0123 is processed once but excluded as an optional face.
        for(int i=0;i<q;++i)for(int j=i+1;j<q;++j)for(int k=j+1;k<q;++k) {
            int abc=(1<<i)|(1<<j)|(1<<k);
            if(!chosen[abc])continue;
            for(int l=max(4,k+1);l<q;++l) {
                int m=abc|(1<<l);
                if(chosen[m^(1<<i)] && chosen[m^(1<<j)] && chosen[m^(1<<k)])
                    quads.push_back(m);
            }
        }
        add_four(0,t-1);
    }
    void add_three(int k,int need) {
        if(!need){complete();return;}
        for(int i=k;i+need<=int(triangles.size());++i) {
            int m=triangles[i];
            chosen[m]=true;
            adjust(m,1);
            add_three(i+1,need-1);
            adjust(m,-1);
            chosen[m]=false;
        }
    }
    void graph() {
        ++graphs;
        if(!f){record();return;}
        triangles.clear();
        // Only triangles whose largest vertex is outside the seed are optional.
        for(int k=h;k<q;++k){
            int front=linked[k]&((1<<k)-1);
            while(front){
                int i=__builtin_ctz(unsigned(front));
                front&=front-1;
                for(int rest=linked[i]&front;rest;rest&=rest-1)
                    triangles.push_back((1<<k)|(1<<i)|(rest&-rest));
            }
        }
        add_three(0,f-(h==4?4:1));
    }
    void add_two(int k,int need) {
        if(!need){graph();return;}
        for(int n=k;n+need<=int(optional_edges.size());++n){
            auto [i,j]=optional_edges[n];
            edge(i,j,1);
            add_two(n+1,need-1);
            edge(i,j,-1);
        }
    }
    void run() {
        h=t?4:(f?3:0);
        if(q>MAXQ || q<h || q<1 || e<0 || f<0 || t<0)throw runtime_error("invalid signature");
        if(e<h*(h-1)/2 || (h==4 && f<4))return;
        for(int i=0;i<q;++i)freq[i]=1;
        for(int j=1;j<q;++j)for(int i=0;i<j;++i)
            if(j<h)edge(i,j,1);else optional_edges.emplace_back(i,j);
        for(int m=0;m<(1<<h);++m)if(__builtin_popcount(unsigned(m))==3){
            chosen[m]=true;
            adjust(m,1);
        }
        if(h==4)adjust(15,1);
        add_two(0,e-h*(h-1)/2);
    }
};
int main(){
    ios::sync_with_stdio(false);
    int q,e,f,t;
    while(cin>>q>>e>>f>>t) {
        Search s;
        s.q=q;s.e=e;s.f=f;s.t=t;
        s.run();
        cout<<q<<' '<<e<<' '<<f<<' '<<t<<' '<<s.graphs<<' '<<s.out.size()<<'\n';
        for(auto &x:s.out){
            for(int j=MAXQ-q;j<MAXQ;++j)cout<<x[j]<<' ';
            cout<<'\n';
        }
        cout.flush();
    }
    return cin.eof()?0:1;
}
