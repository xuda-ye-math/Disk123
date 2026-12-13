#pragma once
// Closed intervals of multiples of 2^-36. Products and quotients use signed
// 128-bit integers. Elementary functions are bounded by integer operations.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

using i64=std::int64_t;
using i128=__int128_t;
using std::min;
using std::max;
inline void insist(bool ok, const char *msg="verification failure") {
    if(!ok){std::cerr<<msg<<"\n";std::abort();}
}
constexpr int BITS=36;
constexpr i64 ONE=i64(1)<<BITS;
inline i64 checked(i128 x){
    insist(x>=-(i128(1)<<61) && x<=(i128(1)<<61),"fixed point range");
    return i64(x);
}
inline i64 floorRatio(i128 a,i64 b){
    insist(b>0);
    return checked(a>=0?a/b:-((-a+b-1)/b));
}
inline i64 ceilRatio(i128 a,i64 b){return -floorRatio(-a,b);}
struct I {
    i64 l,h;
    constexpr I():l(0),h(0){}
    constexpr I(int x):l(i64(x)*ONE),h(l){}
    constexpr I(i64 lo,i64 hi):l(lo),h(hi){}
    static I pt(i64 x){return I(x,x);}
    double left() const{return double(l)/ONE;}
    double right() const{return double(h)/ONE;}
    i64 mid() const{return (l+h)/2;}
    bool cut(I t){l=max(l,t.l);h=min(h,t.h);return l<=h;}
};
inline std::ostream&operator<<(std::ostream&o,I x){return o<<"["<<x.left()<<","<<x.right()<<"]";}
inline I rational(i64 a,i64 b){return {floorRatio(i128(a)*ONE,b),ceilRatio(i128(a)*ONE,b)};}
inline I operator-(I x){return {-x.h,-x.l};}
inline I operator+(I a,I b){return {checked(a.l+b.l),checked(a.h+b.h)};}
inline I operator-(I a,I b){return {checked(a.l-b.h),checked(a.h-b.l)};}
inline I operator*(I a,int b){
    i64 l=checked(i128(a.l)*b),h=checked(i128(a.h)*b);
    return b>=0?I(l,h):I(h,l);
}
inline I operator*(int x,I a){return a*x;}
inline I operator*(I a,I b){
    i128 p=i128(a.l)*b.l,q=i128(a.l)*b.h,r=i128(a.h)*b.l,s=i128(a.h)*b.h;
    return {checked(min(min(p,q),min(r,s))>>BITS),checked((max(max(p,q),max(r,s))+ONE-1)>>BITS)};
}
inline I operator/(I a,I b){
    insist(b.l>0,"division by nonpositive interval");
    return {floorRatio(i128(a.l)*ONE,a.l>=0?b.h:b.l),ceilRatio(i128(a.h)*ONE,a.h>=0?b.l:b.h)};
}
inline I operator/(I a,int b){
    return {floorRatio(a.l,b),ceilRatio(a.h,b)};
}
inline I sq(I a){
    i128 x=i128(a.l)*a.l,y=i128(a.h)*a.h;
    return {a.l<=0&&a.h>=0?0:checked(min(x,y)>>BITS),checked((max(x,y)+ONE-1)>>BITS)};
}
inline i64 floorRoot(i64 x){
    insist(x>=0,"negative radicand");
    if(x==0)return 0;
    const i128 t=i128(x)*ONE;
    unsigned m=std::bit_width(std::uint64_t(x))+BITS;
    i64 r=i64(1)<<((m+1)/2);
    for(;;){
        i64 q=i64(t/r);
        if(q>=r)break;
        r=(r+q)/2;
    }
    insist(i128(r)*r<=t&&i128(r+1)*(r+1)>t,"integer root");
    return r;
}
inline I root(I x){return {floorRoot(x.l),floorRoot(x.h)+1};}
inline I positive(I x){return {max(i64(0),x.l),max(i64(0),x.h)};}
inline I imin(I x,I y){return {min(x.l,y.l),min(x.h,y.h)};}
inline I imax(I x,I y){return {max(x.l,y.l),max(x.h,y.h)};}
inline I hull(I x,I y){return {min(x.l,y.l),max(x.h,y.h)};}
// Enclose atan(a/b) for 0 <= a/b <= 1/2. Use a finer grid inside
// the alternating series, summing 24 terms and bounding by the next one.
inline I smallAtan(int a,int b){
    insist(0<=a&&2*a<=b&&b<=2048&&b>0);
    constexpr int W=56;
    const i128 scale=i128(1)<<W;
    i128 x=scale*a/b,y=x+1,lo=0,hi=0;
    for(int n=0;n<24;n++){
        i128 L=x/(2*n+1),H=y/(2*n+1)+1;
        if(n%2==0){lo+=L;hi+=H;}else{lo-=H;hi-=L;}
        x=x*(a*a)/(b*b); y=y*(a*a)/(b*b)+1;
    }
    hi+=y/49+1;
    const i64 d=i64(1)<<(W-BITS);
    return {floorRatio(lo,d),ceilRatio(hi,d)};
}
// atan(1/2)+atan(1/3) = pi/4.
inline const I quarter=smallAtan(1,2)+smallAtan(1,3);
inline const I PI=4*quarter;
inline const I D=7*PI/24;
inline I cos0(I x){
    insist(x.l>=0&&x.h<=2*ONE);
    I term=1,sum=1;
    for(int j=1;j<=9;j++){
        term=term*sq(x)/(2*j*(2*j-1));
        sum=j%2?sum-term:sum+term;
    }
    // 0 <= remainder <= 2^20/20! < 2^-36.
    return sum+I(0,1);
}
// arctan on [0,1], table plus rigorous remainder. Used to evaluate sector areas.
struct AtanTable {
    static constexpr int N=1024;
    I t[N+1];
    AtanTable(){
        for(int j=0;j<=N;j++)
            t[j]=2*j<=N?smallAtan(j,N):quarter-smallAtan(N-j,N+j);
    }
    I at(i64 s) const {
        insist(0<=s&&s<=ONE);
        int j=int(s/(ONE/N));
        I x=I::pt(s),b=I::pt(j*(ONE/N));
        I z=(x-b)/(1+x*b);
        // 0 <= z <= 1/1024; z-z^3/3 <= atan(z) <= z-z^3/3+z^5/5.
        return t[j]+z-z*sq(z)/3+I(0,1);
    }
    I arg(i64 y,i64 x)const{
        insist(y>0);
        if(x<0)return PI-arg(y,-x);
        if(x<y)return PI/2-arg0(x,y);
        return arg0(y,x);
    }
    I arg0(i64 x,i64 y)const{
        I a=rational(x,y);
        return {at(a.l).l,at(a.h).h};
    }
};
inline const AtanTable AT;
inline I arg(I y,I x){
    insist(y.l>0);
    I a=AT.arg(x.h>=0?y.l:y.h,x.h);
    I b=AT.arg(x.l>=0?y.h:y.l,x.l);
    return {a.l,b.h};
}
inline I acosPoint(i64 x){
    insist(-ONE<=x&&x<=ONE);
    if(x==ONE)return 0;
    if(x==-ONE)return PI;
    return arg(root(1-sq(I::pt(x))),I::pt(x));
}
inline I acos0(I x){return {acosPoint(x.h).l,acosPoint(x.l).h};}
