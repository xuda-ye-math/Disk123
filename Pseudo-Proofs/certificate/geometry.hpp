#pragma once
#include "interval.hpp"
constexpr i64 SCALE=100000;  // all certificate data other than grid indices
using Triple = std::array<int,3>;
using Box = std::array<I,3>;
constexpr Triple types[]={{1,1,1},{1,1,2},{1,1,3},{1,2,2},{1,2,3},
                           {1,3,3},{2,2,2},{2,2,3},{2,3,3},{3,3,3}};
// Numerators of lower bounds on angles in radians, denominator 1000.
constexpr Triple lowerBounds[]={{520,520,520},{520,520,335},{520,520,250},
    {870,335,335},{960,335,250},{1130,250,250},{720,720,720},
    {760,760,580},{960,630,630},{840,840,840}};
inline I angleLow(int i,int j,int k){
    Triple t={i,j,k}; std::sort(t.begin(),t.end());
    for(int a=0;a<10;a++)if(types[a]==t)
        for(int v=0;v<3;v++)if(t[v]==i)return rational(lowerBounds[a][v],1000);
    std::abort();
}
inline int pairId(int i,int j){
    if(i>j)std::swap(i,j);
    return i==1?j-1:i==2?j+1:5;
}
struct Profile{
    // x = 100 times the separation beyond tangency. Other entries are in units of 1/SCALE.
    struct Knot{int x;std::array<I,24> val;};
    std::vector<Knot> p;
    Profile(std::string file){
        std::ifstream s(file);insist(s.good(),"missing profiles");int x;
        while(s>>x){
            insist(x==5*int(p.size())&&x<=200,"bad knot");
            Knot k;k.x=x;
            for(int j=0;j<24;j++){
                i64 z;insist(bool(s>>z)&&0<=z&&z<10*SCALE,"profile value");
                k.val[j]=rational(z,SCALE);
                if(x==0||(x<=60&&j>=18))insist(z==0);
                if(x>0&&j<18)insist(z>0);
            }
            p.push_back(k);
        }
        insist(p.size()==41&&s.eof(),"incomplete profile");
    }
    I eval(int id,I h)const{
        I t=100*h;
        insist(t.l>=0&&t.h<=200*ONE);
        int a=int(t.l/(5*ONE));
        if(a==int(p.size())-1)return p.back().val[id];
        I v;
        for(int b=a+1;b<int(p.size());b++){
            auto &k=p[b-1];auto &l=p[b];
            I q=t;insist(q.cut(I(k.x*ONE,l.x*ONE)));
            I r=(q-k.x)/(l.x-k.x);
            I w=k.val[id]+(l.val[id]-k.val[id])*r;
            v=b==a+1?w:hull(v,w);
            if(l.x*ONE>=t.h)break;
        }
        return v;
    }
};
inline Box side(Triple t,Box gap){
    Box a;
    for(int v=0;v<3;v++)a[v]=gap[v]+t[(v+1)%3]+t[(v+2)%3];
    return a;
}
inline I area2(Box a){
    I x=a[0],y=a[1],z=a[2];
    return (x+y+z)*(y+z-x)*(z+x-y)*(x+y-z)/16;
}
inline I angle(Box a,int v,I A){
    return arg(A*4,sq(a[(v+1)%3])+sq(a[(v+2)%3])-sq(a[v]));
}
inline I energy(Triple t,Box a,I A){
    // subtract a constant times the sum of angles to limit interval widths
    int w=min(t[0],min(t[1],t[2]));w*=w;
    I S=w*PI;
    for(int v=0;v<3;v++)
        if(t[v]*t[v]!=w)S=S+(t[v]*t[v]-w)*angle(a,v,A);
    return D*A-S/2;
}
inline I tightEnergy(Triple t){
    Box a=side(t,{});
    return energy(t,a,root(area2(a)));
}
inline I tightAngle(int i,int j,int k){
    Box a=side({i,j,k},{});
    return angle(a,0,root(area2(a)));
}
