#pragma once
#include "fees.hpp"
// For a single role at an edge store a set of functions
//     G -> min(cap, rate * G).
// A function dominated in both coordinates can safely be dropped.
struct Demand{
    i64 cap,rate;
    bool dominates(const Demand &t)const{return cap>=t.cap&&rate>=t.rate;}
};
struct List{
    std::vector<Demand> a;
    void push(Demand x){
        for(auto y:a)if(y.dominates(x))return;
        a.erase(std::remove_if(a.begin(),a.end(),[x](Demand y){return x.dominates(y);}),a.end());
        a.push_back(x);
    }
    void add(i64 loss,i64 defect){
        if(loss<=0)return;
        push({loss,ceilRatio(i128(loss)*ONE,defect)});
    }
    // a0 lower bound for h, G upper bound for g/h. Units 2^-36.
    i64 value(i64 a0,i64 G)const{
        i64 best=0;
        for(auto x:a){
            i64 y=ceilRatio(i128(x.rate)*G,ONE);
            if(a0>0)y=min(y,ceilRatio(i128(x.cap)*ONE,a0));
            best=max(best,y);
        }
        insist(best<INF,"demand bound");
        return best;
    }
};
struct Table{
    List states[81],all;
    List& get(int a,int b){return states[9*a+b];}
    void finish(){for(auto &s:states)for(auto x:s.a)all.push(x);}
};
struct Fans {
    const Fees &F;
    const Tail &tail;
    std::vector<Table> minus,plus,opp;
    Fans(const Fees &fees,const Tail &limits):F(fees),tail(limits),minus(6561),plus(6561),opp(729){}
    struct Matrix {
        i64 m[3][3];
        static Matrix identity(){
            Matrix s;for(int i=0;i<3;i++)for(int j=0;j<3;j++)s.m[i][j]=i==j?0:INF;
            return s;
        }
        Matrix operator*(const Matrix &b)const{
            Matrix c;
            for(int i=0;i<3;i++)for(int j=0;j<3;j++)
                c.m[i][j]=min({m[i][0]+b.m[0][j],m[i][1]+b.m[1][j],m[i][2]+b.m[2][j]});
            return c;
        }
    };
    int i=0;
    int w[32]{};
    long long count=0,nneg=0,nzero=0,npos=0;
    void process(int n,I defect){
        auto W=[&](int j){return w[(j+n)%n];};
        // A finite path of <=30 edges costs at most 60*UNIT in
        // absolute value before adding the coefficient of X.
        insist(3<=n && n<=30,"word length");
        Matrix M[32]; int coeff=0;
        Matrix cycle=Matrix::identity();
        for(int z=0;z<n;z++){
            int j=W(z),k=W(z-1),l=W(z+1),a=W(z-2),b=W(z+2);
            coeff+=multiple(i,j,l);
            for(int c=0;c<3;c++)for(int d=0;d<3;d++)
                M[z].m[c][d]=F.fee(i,j,k,l,a,b,c+1,d+1);
            cycle=cycle*M[z];
        }
        i64 extra=F.partX(coeff);
        i64 cheapest=extra+min({cycle.m[0][0],cycle.m[1][1],cycle.m[2][2]});
        ++count;
        if(defect.l<=0&&defect.h>=0){
            // No need to decide whether the angle defect vanishes exactly.
            insist(cheapest>=0,"unresolved angle defect");++nzero;return;
        }
        bool neg=defect.h<0;
        i64 delta=neg?-defect.h:defect.l;
        if(neg)++nneg;else ++npos;
        if(cheapest>=0)return;
        for(int z=0;z<n;z++){
            int j=W(z),k=W(z-1),l=W(z+1),a=W(z-2),b=W(z+2);
            Matrix rest=Matrix::identity();
            for(int off=2;off<=n-2;off++)rest=rest*M[(z+off)%n];
            // Four prescribed tips e,c,d,f give three consecutive steps.
            // For n=3 the empty product forces e=f.
            for(int c=0;c<3;c++)for(int d=0;d<3;d++){
                int r=code(i,j,k,l,a,b,c+1,d+1);
                int o=code(i,k,j,l,b,d+1);
                for(int f=0;f<3;f++){
                    i64 mid=extra+M[z].m[c][d]+M[(z+1)%n].m[d][f];
                    i64 best=INF;
                    for(int e=0;e<3;e++){
                        i64 cost=mid+M[(z+n-1)%n].m[e][c]+rest.m[f][e];
                        if(cost>=0)continue;
                        best=min(best,cost);
                        int A=code(W(z-3),e+1),B=code(W(z+3),f+1);
                        if(neg)minus[r].get(A,B).add(-cost,delta);
                        else if(i==3&&j==1&&(k==3||l==3))
                            plus[r].get(A,B).add(-cost,delta);
                    }
                    if(!neg&&best<0){
                        int A=code(c+1,W(z-2)),C=code(f+1,W(z+3));
                        opp[o].get(A,C).add(-best,delta);
                    }
                }
            }
        }
    }
    // Generate all words up to cyclic shift. Keep both orientations.
    bool leastRotation(int n)const{
        for(int r=1;r<n;r++)for(int k=0;k<n;k++){
            if(w[(k+r)%n]<w[k])return false;
            if(w[(k+r)%n]>w[k])break;
        }
        return true;
    }
    I angleFloor[4][4]{};
    void extend(int n,I open,I lb){
        if(lb.l>2*PI.h||(i!=1&&open.l>(2*PI+tail.limit(i)).h))return;
        insist(n<31,"unexpected degree");
        if(n>=3){
            I d=2*PI-open-F.theta[i][w[n-1]][w[0]];
            if((i==1||d.h>=-tail.limit(i).h)&&(lb+angleFloor[w[n-1]][w[0]]).l<=2*PI.h
                &&leastRotation(n))process(n,d);
        }
        for(int j=w[0];j<=3;j++){
            w[n]=j;
            extend(n+1,open+F.theta[i][w[n-1]][j],lb+angleFloor[w[n-1]][j]);
        }
    }
    void run(){
        std::cout<<"center  words  negative  unresolved  positive  beta/1000  cutoff/10\n";
        for(i=1;i<=3;i++){
            count=nneg=nzero=npos=0;
            for(int j=1;j<=3;j++)for(int k=1;k<=3;k++)angleFloor[j][k]=angleLow(i,j,k);
            for(int j=1;j<=3;j++){w[0]=j;extend(1,I(0),I(0));}
            std::cout<<i<<" "<<count<<" "<<nneg<<" "<<nzero<<" "<<npos<<" "<<tail.beta[i]<<" "<<tail.cutoff[i]<<std::endl;
        }
        for(auto &t:minus)t.finish();
        for(auto &t:plus)t.finish();
        for(auto &t:opp)t.finish();
    }
};
