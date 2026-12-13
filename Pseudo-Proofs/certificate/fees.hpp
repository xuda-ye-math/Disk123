#pragma once
#include "geometry.hpp"
// Fees read in units of 10^-5, computed in units of 10^-10. An extra exact multiple of X=E0(123)
// belongs to the two types 2;13 (+1) and 2;33 (-2) only.
constexpr i64 UNIT=10000000000LL;
constexpr i64 GAIN=UNIT/10000;
static_assert(UNIT%SCALE==0);
constexpr i64 INF=i64(1)<<58;
template<typename... Args> inline int code(Args... args){
    int c=0;
    for(int x:{args...}){insist(1<=x&&x<=3,"letter");c=3*c+x-1;}
    return c;
}
inline std::array<int,8> decode(int u){
    std::array<int,8> a;
    for(int j=7;j>=0;j--){a[j]=1+u%3;u/=3;}
    return a;
}
inline int multiple(int i,int j,int k){
    return i!=2?0:j==3&&k==3?-2:j+k==4&&j!=k?1:0;
}
struct Fees {
    i64 V[4][6]{},T[6561]{};
    I theta[4][4][4]{};
    I X=tightEnergy({1,2,3});
    i64 corner(int i,int j,int k)const{return V[i][pairId(j,k)];}
    i64 partX(int c)const{return floorRatio(i128(c)*UNIT*(c>=0?X.l:X.h),ONE);}
    i64 fee(int i,int j,int k,int l,int a,int b,int c,int d)const{
        return corner(i,j,l)+T[code(i,j,k,l,a,b,c,d)];
    }
    Fees(std::string file){
        insist(X.l>-ONE && X.h<0,"range and sign of E0(123)");
        std::ifstream f(file);insist(f.good(),"missing fees");
        auto read=[&](i64 &y){
            insist(bool(f>>y)&&-SCALE<=y&&y<=SCALE,"fee outside range");
            y*=UNIT/SCALE;
        };
        for(int i=1;i<=3;i++)for(i64 &y:V[i])read(y);
        for(i64 &y:T)read(y);
        f>>std::ws;insist(f.eof(),"trailing fees");
        for(int i=1;i<=3;i++)for(int j=1;j<=3;j++)for(int k=1;k<=3;k++)
            theta[i][j][k]=tightAngle(i,j,k);
        for(int n=0;n<6561;n++){
            auto [i,j,k,l,a,b,c,d]=decode(n);
            insist(code(i,j,k,l,a,b,c,d)==n);
            insist(T[n]==T[code(i,j,l,k,b,a,d,c)]&&T[n]==-T[code(j,i,k,l,c,d,a,b)],"transfer symmetry");
        }
        for(Triple r:types){
            auto [i,j,k]=r;
            int c=multiple(i,j,k)+multiple(j,k,i)+multiple(k,i,j);
            i64 sum=corner(i,j,k)+corner(j,k,i)+corner(k,i,j);
            if(r==Triple{1,2,3})insist(c==1&&sum==0,"123");
            else if(r==Triple{2,3,3})insist(c==-2&&sum==0,"233");
            else insist(!c&&i128(sum+GAIN)*ONE<=i128(tightEnergy(r).l)*UNIT,"tight energy");
        }
    }
};
// Large *negative* defect: check nonnegativity of all cycle weights
// B + beta * sum(theta) via a feasible distance label on 3^5 states.
struct Tail {
    i64 bound[4]{};
    // Numerators in thousandths for beta, in tenths for the cutoff.
    int beta[4]={0,0,56,51};
    int cutoff[4]={0,0,70,40};
    I limit(int i) const{return rational(cutoff[i],10);}
    Tail(const Fees& F){
        for(int i=2;i<=3;i++){
            struct Step {int from,to;i64 cost;};
            std::vector<Step> steps;
            i64 p=beta[i]*(UNIT/1000);
            for(int h=0;h<6561;h++){
                auto [z,j,k,l,a,b,c,d]=decode(h);if(i!=z)continue;
                i64 w=F.fee(i,j,k,l,a,b,c,d)+F.partX(multiple(i,j,l))
                       +floorRatio(i128(p)*F.theta[i][j][l].l,ONE);
                // At most 243 * 2187 relaxations, so every distance
                // has absolute value at most 243 * 2187 * 5 * UNIT.
                insist(w>=-5*UNIT&&w<=5*UNIT,"tail weight");
                steps.push_back({code(a,k,j,l,c),code(k,j,l,b,d),w});
            }
            insist(steps.size()==2187);
            i64 label[243]{};
            for(int r=0;r<243;r++){
                bool done=true;
                for(auto e:steps)if(label[e.to]>label[e.from]+e.cost){
                    label[e.to]=label[e.from]+e.cost;
                    done=false;
                }
                if(done)break;
            }
            for(auto e:steps)insist(label[e.to]<=label[e.from]+e.cost,"tail cycle");
            bound[i]=p+ceilRatio(i128(p)*2*PI.h,limit(i).l);
        }
    }
};
