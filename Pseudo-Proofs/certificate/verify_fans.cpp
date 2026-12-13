#include "angles.hpp"
#include <iomanip>
struct Patch {
    const Fans &fans;
    int i,j,r0,r1,o0,o1;
    // Four roles at ij. The pairs of adjacent shared states for these
    // roles are (A,B), (C,D), (A,C), (B,D), respectively.
    Patch(const Fans &data,int n):fans(data){
        auto [x,y,k,l,a,b,c,d]=decode(n);
        i=x;j=y;
        r0=code(i,j,k,l,a,b,c,d);
        r1=code(j,i,k,l,c,d,a,b);
        o0=code(k,a,i,j,c,l);
        o1=code(l,b,i,j,d,k);
    }
    i64 test(const Ratios &r,bool &extended)const{
        auto radial=[&](int which,int index,int z){
            int center=which==0?i:j;
            Change g=r.g[which];
            auto get=[z](const Table &tab)->const List&{return z<0?tab.all:tab.states[z];};
            i64 v=max({get(fans.minus[index]).value(r.hmin,g.down),
                        get(fans.plus[index]).value(r.hmin,g.up),
                        ceilRatio(i128(fans.tail.bound[center])*g.down,ONE)});
            insist(v>=0&&v<INF,"endpoint bound");
            return v;
        };
        i64 s=radial(0,r0,-1)+radial(1,r1,-1)
             +fans.opp[o0].all.value(r.hmin,r.g[2].opposite)
             +fans.opp[o1].all.value(r.hmin,r.g[3].opposite);
        if(s<=r.budget-GAIN)return s;
        extended=true;
        i64 m[4][81];
        for(int z=0;z<81;z++){
            m[0][z]=radial(0,r0,z);
            m[1][z]=radial(1,r1,z);
            m[2][z]=fans.opp[o0].states[z].value(r.hmin,r.g[2].opposite);
            m[3][z]=fans.opp[o1].states[z].value(r.hmin,r.g[3].opposite);
        }
        i64 ans=0;
        for(int A=0;A<9;A++)for(int D=0;D<9;D++){
            i64 x=0,y=0;
            for(int B=0;B<9;B++)x=max(x,m[0][9*A+B]+m[3][9*B+D]);
            for(int C=0;C<9;C++)y=max(y,m[1][9*C+D]+m[2][9*A+C]);
            ans=max(ans,x+y);
        }
        return ans;
    }
};
struct Check{
    const Profile &profile;
    const Fans &fans;
    int i=0,j=0,k=0,l=0;
    long long tests=0,extended=0,boxes=0,bad=0;
    int depthMax=0;
    i64 minMargin=INF;
    double worst=0;
    std::string where;
    Check(const Profile &p,const Fans &f):profile(p),fans(f){}
    void split(I a,I b,I fa,I fb,const std::vector<int>& todo,int depth=0){
        ++boxes;depthMax=max(depth,depthMax);
        Ratios box(i,j,k,l,a,b,fa,fb);
        std::vector<int> left;
        for(int p:todo){
            bool ex=false;
            i64 s=Patch(fans,p).test(box,ex);
            ++tests;extended+=ex;
            if(s<=box.budget-GAIN){minMargin=min(minMargin,box.budget-s);continue;}
            if(depth<13)left.push_back(p);
            else{
                ++bad;
                double r=double(s)/box.budget;
                if(r>worst){
                    worst=r;
                    where="";for(int h:decode(p))where+=std::to_string(h);
                    where+=" h="+std::to_string(b.right());
                }
            }
        }
        if(left.empty())return;
        I m=(a+b)/2,fm=(fa+fb)/2;
        split(a,m,fa,fm,left,depth+1);
        split(m,b,fm,fb,left,depth+1);
    }
    void run(int z){
        auto r=decode(z*81);i=r[0];j=r[1];k=r[2];l=r[3];
        std::vector<int> todo;
        for(int h=0;h<81;h++)todo.push_back(z*81+h);
        int idx=3*pairId(i,j);
        auto budget=[&](const Profile::Knot &w){return w.val[idx+k-1]+w.val[idx+l-1];};
        for(int a=1;a<int(profile.p.size());a++){
            auto &u=profile.p[a-1],&v=profile.p[a];
            split(rational(u.x,100),rational(v.x,100),budget(u),budget(v),todo);
        }
    }
};
int main(int argc,char**argv){
    Fees fees(argc>1?argv[1]:"data/fees.txt");
    Profile p(argc>2?argv[2]:"data/geometry.txt");
    Tail tail(fees); Fans fans(fees,tail);fans.run();
    std::vector<Check> workers;
    for(int z=0;z<81;z++)workers.emplace_back(p,fans);
    #pragma omp parallel for schedule(dynamic)
    for(int z=0;z<81;z++)workers[z].run(z);
    long long tested=0,extended=0,boxes=0,bad=0;
    int depth=0;i64 gap=INF;
    for(auto &w:workers){
        tested+=w.tests;extended+=w.extended;boxes+=w.boxes;bad+=w.bad;
        depth=max(depth,w.depthMax);gap=min(gap,w.minMargin);
        if(w.bad)std::cout<<"FAIL "<<w.where<<" worst="<<std::setprecision(10)<<w.worst<<" count="<<w.bad<<"\n";
    }
    std::cout<<"patches 6561, boxes "<<boxes<<", tests "<<tested<<", extended "<<extended<<", max depth "<<depth<<", minimum margin (10^-10) "<<gap<<"\n";
    if(bad){std::cout<<"FAILED "<<bad<<std::endl;return 1;}
    insist(gap>=GAIN);
    std::cout<<"PASS fans with gain 1/10000"<<std::endl;
    return 0;
}
