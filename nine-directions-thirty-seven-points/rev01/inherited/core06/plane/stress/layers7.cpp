#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
constexpr int p=10007,N=17;
using perm=array<int,7>;
int inverse_p[p];
using row=array<int,N>;
struct Mat{
    row piv[N]{};
    int rank=0;
    void add(row x){
        for(int i=0;i<N;i++)if(x[i]){
            if(!piv[i][i]){
                int inv=inverse_p[x[i]];
                for(int j=i;j<N;j++)piv[i][j]=(inv*x[j])%p;
                ++rank;return;
            }
            int a=p-x[i];
            for(int j=i+1;j<N;j++)x[j]=(x[j]+a*piv[i][j])%p;
        }
    }
};
struct Checker{
    int h[7]; int slopes[4]={1,13,37,101};
    vector<perm> choices[7];
    long long cnt[5]={1,0,0,0,0}, rejected[5]{};
    int avoid[7]{};
    bool check(int k,int from,const Mat& m){
        if(m.rank==N){++rejected[k];return true;}
        if(k==4){cout<<"INCONCLUSIVE\n";return false;}
        for(int i=from;i<4+k;i++)for(auto sigma:choices[i]){
            bool ok=true;
            for(int a=0;a<7;a++)if(avoid[a]&(1<<sigma[a])){ok=false;break;}
            if(!ok)continue;
            cnt[k+1]++;
            Mat t=m;
            for(int a=0;a<7;a++){
                int b=sigma[a];
                row w{};
                if(h[a])w[h[a]-1]=1;
                if(h[b])w[h[b]-1]=p-1;
                if(a)w[3+a]=slopes[k];
                w[10+b]=p-slopes[k];
                t.add(w);
                avoid[a]|=1<<b;
            }
            if(!check(k+1,i+1,t))return false;
            for(int a=0;a<7;a++)avoid[a]^=1<<sigma[a];
        }
        return true;
    }
    bool run(){
        perm pi{0,1,2,3,4,5,6};
        do{
            bool ok=true;
            for(int a=0;a<7;a++)if(h[a]==h[pi[a]]){ok=false;break;}
            if(ok)choices[pi[0]].push_back(pi);
        }while(next_permutation(pi.begin(),pi.end()));
        bool b=check(0,0,Mat{});
        for(int i=0;i<=4;i++)cout<<i<<" "<<cnt[i]<<" "<<rejected[i]<<"\n";
        return b;
    }
};
int main(){
    for(int i=1;i<p;i++)for(int j=1;j<p;j++)if((i*j)%p==1){inverse_p[i]=j;break;}
    for(int i=1;i<p;i++)if(!inverse_p[i])return 1;
    Checker blocks[] = {{{0,0,0,1,2,3,4}},{{0,0,1,1,2,3,4}}};
    for(auto& c:blocks)if(!c.run())return 2;
    Checker bad{{0,0,1,1,2,3,4},{1,1,1,1}};
    if(bad.run())return 3;
    cout<<"Expected inconclusive on repeated slopes\n";
    cout<<"PASS\n";
}
