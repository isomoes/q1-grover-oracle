// Local half-circuit projections. A field is (target, control, partner).
#include <stdio.h>
#undef NDEBUG
#include <assert.h>
#include <stdint.h>
using U = uint64_t;
constexpr int T=16,C=8;
U field(int i,int x){return U(x)<<(5*i);}
struct Half {
    U value=0, mask=0, inner=0, imask=0;
    bool fits(Half b) const {
        return !(((value^b.value)&mask&b.mask) | ((inner^b.inner)&imask&b.imask));
    }
    Half join(Half b) const {
        return {value|b.value,mask|b.mask,inner|b.inner,imask|b.imask};
    }
};
Half gate(int i,int j,int role,bool inner=false){
    U m=field(i,31),v=0;
    if(role){
        m|=field(j,31);
        v=field(i,role+j)|field(j,(24-role)+i);
    }
    return inner ? Half{0,0,v,m} : Half{v,m,0,0};
}
struct Node {Half h; int next;};
struct Table {
    Node nodes[2048];
    int size=0,head[65536]={},keys[2048],count=0;
    void put(int x,int y,Half h){
        int k=x+256*y;
        if(!head[k]) keys[count++]=k;
        assert(size+1<2048);
        nodes[++size]={h,head[k]};
        head[k]=size;
    }
    void init(int i){
        for(int a=0;a<16;a++){
            int j=a%8,r=j==i ? 0 : a<8 ? T : C;
            if(!r && a>=8) continue;
            Half h=gate(i,j,r);
            int x=(1<<i)^(r==T ? 1<<j : 0);
            int y=(1<<i)^(r==C ? 1<<j : 0);
            put(x,y,h.join(gate(i,i,0,true)));
            for(int k=0;k<8;k++) if(k!=i) for(int s=C;s<=T;s+=8){
                if(k==j && s==r) continue; // Repeated adjacent gates cancel.
                Half b=h.join(gate(i,k,s,true));
                // The relevant partner row is unchanged or has one added bit.
                for(int t=0;t<=8;t++){
                    if(t==k) continue;
                    Half z=t==8 ? Half{0,field(k,s),0,0} : gate(k,t,s);
                    if(!b.fits(z)) continue;
                    int d=(1<<k)^(t==8 ? 0 : 1<<t);
                    put(x^(s==T ? d : 0), y^(s==C ? d : 0), b.join(z));
                }
            }
        }
    }
} tab[8];
struct Pair {Half a,b;};
// Upper bound: each side has fewer than 2048 projections per row.
Pair opts[8][65536];
int sizes[8],order[8],best;
Pair answer;
void visit(int depth,Pair p){
    if(depth==8){
        int cost=0;
        U layers[]={p.a.value,p.a.inner,p.b.inner,p.b.value};
        for(int i=0;i<8;i++) for(U w:layers)
            cost+=bool(w&field(i,T));
        if(cost<best) best=cost,answer=p;
        return;
    }
    int i=order[depth];
    for(int j=0;j<sizes[i];j++){
        const Pair &q=opts[i][j];
        if(p.a.fits(q.a) && p.b.fits(q.b)){
            visit(depth+1,{p.a.join(q.a),p.b.join(q.b)});
            if(best<=14) return;
        }
    }
}
int solve(int *m,int *d){
    int x[256]={},y[256]={};
    for(int j=1;j<256;j++){
        int i=__builtin_ctz(j);
        x[j]=x[j&(j-1)]^m[i];
        y[j]=y[j&(j-1)]^d[i];
    }
    for(int i=0;i<8;i++){
        auto &t=tab[i];
        int n=0;
        for(int j=0;j<t.count;j++){
            int k=t.keys[j],l=t.head[x[k%256]+256*y[k/256]];
            for(;l;l=t.nodes[l].next)
                for(int r=t.head[k];r;r=t.nodes[r].next){
                    assert(n<65536);
                    opts[i][n++]={t.nodes[l].h,t.nodes[r].h};
                }
        }
        if(!n) return 17;
        sizes[i]=n;
        int j=i;
        while(j && sizes[order[j-1]]>n) order[j]=order[j-1],--j;
        order[j]=i;
    }
    best=17;
    visit(0,{});
    return best;
}
int main(){
    for(int i=0;i<8;i++) tab[i].init(i);
    int m[8],d[8],n;
    while(scanf("%d",&n)==1){
        for(int j=0;j<n;j++){
            for(int &v:m) if(scanf("%d",&v)!=1) return 2;
            for(int &v:d) if(scanf("%d",&v)!=1) return 2;
            int g=solve(m,d);
            printf("%d",g);
            U layers[]={answer.a.value,answer.a.inner,answer.b.inner,answer.b.value};
            if(g<=16) for(U w:layers)
                printf(" %llu",(unsigned long long)w);
            puts("");
        }
        fflush(stdout);
    }
}
