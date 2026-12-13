#pragma once
#include "fans.hpp"
// Upper bounds for g(h)/h valid on [a,b] for h>0. Here the edge ij
// lengthens, k is the opposite radius. Compute both endpoint roles by
// swapping i,j. Quantities returned are integer upper endpoints (2^-36).
struct Change {
    i64 down,up,opposite;
};
inline I angleWithSides(I x,I y,I z){
    I cs=(sq(y)+sq(z)-sq(x))/(2*y*z);
    insist(cs.cut({-ONE,ONE}),"cosine");
    return acos0(cs);
}
inline Change values(int i,int j,int k,I h){
    if(!h.h)return {0,0,0};
    I x=i+j+h,y=j+k,z=i+k;
    I t=tightAngle(i,j,k),u=tightAngle(k,i,j);
    I R=positive(t-imax(angleWithSides(y,x,z),angleLow(i,j,k)));
    I O=positive(imin(angleWithSides(x,y,z),PI-angleLow(i,j,k)-angleLow(j,i,k))-u);
    I P;
    if(i==3&&j==1&&k==3)P=positive(angleWithSides(y,imin(x,root(I(20))),z)-t);
    return {R.h,P.h,O.h};
}
inline Change bounds(int i,int j,int k,I a,I b){
    Change v=values(i,j,k,a),w=values(i,j,k,b);
    I x=i+j+hull(a,b),y=j+k,z=i+k;
    I Q=area2({x,y,z}),L,M;
    if(Q.l>0){
        I A=root(Q);
        L=(sq(x)+sq(y)-sq(z))/(4*x*A);
        M=x/(2*A);
    }
    auto bound=[&](i64 lo,i64 hi,i64 derivative){
        // g is nondecreasing. Also g(h)<=g(a)+(h-a) max(0,derivative).
        i64 ans=a.l>0?ceilRatio(i128(hi)*ONE,a.l):INF;
        if(Q.l>0){
            I q=I::pt(lo);
            i64 first=a.l>0?(q/a).h:0;
            if(a.l==0)insist(a.h==0&&lo==0);
            i64 last=((q+(b-a)*I::pt(max(derivative,i64(0))))/b).h;
            ans=min(ans,max(first,last));
        }
        insist(ans>=0&&ans<INF);
        return ans;
    };
    return {bound(v.down,w.down,L.h),
        i==3&&j==1&&k==3?bound(v.up,w.up,-L.l):0,
        bound(v.opposite,w.opposite,M.h)};
}
struct Ratios{
    i64 hmin,budget; // hmin in 2^-36, budget in 10^-10
    Change g[4];
    Ratios(int i,int j,int k,int l,I a,I b,I Fa,I Fb){
        hmin=a.l;
        // F/h is monotone (possibly constant) on a segment of affinity.
        i64 m=(Fb/b).l;
        if(a.l>0)m=min(m,(Fa/a).l);else insist(a.h==0&&Fa.l==0&&Fa.h==0);
        budget=floorRatio(i128(m)*UNIT,ONE);insist(budget>0);
        Change x=bounds(i,j,k,a,b),y=bounds(i,j,l,a,b);
        Change u=bounds(j,i,k,a,b),v=bounds(j,i,l,a,b);
        g[0]={x.down+y.down,x.up+y.up,0};
        g[1]={u.down+v.down,u.up+v.up,0};
        g[2]={0,0,x.opposite};
        g[3]={0,0,y.opposite};
    }
};
