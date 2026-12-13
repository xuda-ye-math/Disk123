#include "geometry.hpp"
#include <iomanip>
struct Verifier{
    const Profile &p;
    Triple t;
    I E0;
    Box cosMin;
    Triple id;
    long long smallCount=0,largeCount=0;
    int depthMax=0;
    Verifier(const Profile& table,Triple r):p(table),t(r),E0(tightEnergy(t)){
        for(int v=0;v<3;v++){
            int k=t[v],i=t[(v+1)%3],j=t[(v+2)%3];
            cosMin[v]=cos0(angleLow(k,i,j));
            id[v]=pairId(i,j);
        }
    }
    // Check second derivative signs in gaps <= .60.
    bool derivatives(Box a,I Q,bool diagonal){
        if(Q.l<=0)return false;
        for(int v=0;v<3;v++){
            int k=t[v],i=t[(v+1)%3],j=t[(v+2)%3];
            I X=sq(a[v]),Y=sq(a[(v+1)%3]),Z=sq(a[(v+2)%3]);
            I N=D*X*(Y+Z-X)+(i*i+j*j-2*k*k)*X+(i*i-j*j)*(Y-Z);
            I NX=D*(Y+Z-2*X)+(i*i+j*j-2*k*k);
            I NY=D*X+(i*i-j*j);
            if((16*Q*NY-N*(X+Z-Y)).l<0)return false;
            if(diagonal&&(8*Q*(2*X*NX-N)-N*X*(Y+Z-X)).h>0)return false;
        }
        return true;
    }
    bool angles(Box a)const{
        for(int v=0;v<3;v++){
            I x=a[v],y=a[(v+1)%3],z=a[(v+2)%3];
            if((sq(y)+sq(z)-sq(x)-2*y*z*cosMin[v]).h>0)return false;
        }
        return true;
    }
    static int widest(Box b){
        int v=0;
        for(int j=1;j<3;j++)if(b[j].h-b[j].l>b[v].h-b[v].l)v=j;
        return v;
    }
    void splitSmall(Box b,bool diagonal,int depth=0){
        ++smallCount;
        Box a=side(t,b);
        I Q=area2(a);
        if(angles(a)&&derivatives(a,Q,diagonal))return;
        int v=widest(b);
        if(depth>51){
            std::cerr<<"small box "<<t[0]<<t[1]<<t[2]<<" "<<b[0]<<b[1]<<b[2]<<" diagonal="<<diagonal<<" angles="<<angles(a)<<"\n";
            std::abort();
        }
        Box c=b;b[v].h=c[v].l=b[v].mid();
        splitSmall(b,diagonal,depth+1);splitSmall(c,diagonal,depth+1);
    }
    void small(){
        I h(0,rational(60,100).h);
        splitSmall({h,h,h},false);
        for(int v=0;v<3;v++){
            Box b{};b[v]=h;
            // On this coordinate axis check the pure second derivatives as well.
            splitSmall(b,true);
            for(auto &k:p.p)if(k.x>0&&k.x<=60){
                b[v]=rational(k.x,100);
                Box a=side(t,b);
                I E=energy(t,a,root(area2(a)));
                insist((E-E0-k.val[3*id[v]+t[v]-1]).l>=0,"short chord");
            }
        }
    }
    // In the power diagram put G=i+j+2. A signed height Y satisfies
    // 8 A Y = x W and Y^2 <= (G^2-x^2)(x^2-(i-j)^2)/(4 x^2).
    // The interval includes BOTH signs until the linear equation is used.
    bool certify(Box b){
        Box a=side(t,b);
        I Q=positive(area2(a)),A=root(Q);
        I rhs=E0;
        for(int v=0;v<3;v++){
            int k=t[v],i=t[(v+1)%3],j=t[(v+2)%3];
            I x=a[v],X=sq(x),U=sq(a[(v+1)%3]),V=sq(a[(v+2)%3]);
            I G=i+j+2;
            I W=U+V-X+(i*i+j*j-2*k*k)+2*(i+j-2*k)-(i-j)*G*(V-U)/X;
            I H2=positive((sq(G)-X)*(X-(i-j)*(i-j))/(4*X));
            I M=x*W;
            if((sq(M)-64*Q*H2).l>0)return true;
            I Y=root(H2);
            Y.l=-Y.h;
            if(A.l>0 && !Y.cut(M/(8*A)))return true;
            I eta=p.eval(18+id[v],b[v]);
            rhs=rhs+p.eval(3*id[v]+k-1,b[v])+eta*Y;
        }
        return A.l>0&&angles(a)&&energy(t,a,A).l>=rhs.h;
    }
    void splitLarge(Box b,int depth=0){
        ++largeCount;depthMax=max(depthMax,depth);
        // Gaps of equal-radius vertices can be sorted.
        for(int v=0;v<2;v++)if(t[v]==t[v+1]&&b[v].l>b[v+1].h)return;
        if(max({b[0].h,b[1].h,b[2].h})<=rational(60,100).l)return;
        if(certify(b))return;
        int v=widest(b);
        if(depth>=69){
            std::cerr<<std::setprecision(12)<<"long box "<<t[0]<<t[1]<<t[2]<<" "<<b[0]<<b[1]<<b[2]<<" angles="<<angles(side(t,b))<<"\n";
            std::abort();
        }
        Box c=b;b[v].h=c[v].l=b[v].mid();
        splitLarge(b,depth+1);splitLarge(c,depth+1);
    }
    void run(){
        small();
        I h(0,2*ONE);
        splitLarge({h,h,h});
    }
};
int main(int argc,char**argv){
    std::cout<<"Power diagram, weights (r+1)^2\n";
    Profile p(argc>1?argv[1]:"data/geometry.txt");
    int q=argc>2?std::stoi(argv[2]):-1;
    insist(q>=-1&&q<10);
    std::array<long long,10> small{},large{};
    std::array<int,10> depth{};
    #pragma omp parallel for schedule(dynamic)
    for(int j=0;j<10;j++)if(q<0||q==j){
        Verifier V(p,types[j]);V.run();
        small[j]=V.smallCount;large[j]=V.largeCount;depth[j]=V.depthMax;
    }
    std::cout<<"radii  short_boxes  general_boxes  general_depth\n";
    for(int j=0;j<10;j++)if(q<0||q==j){
        for(int v:types[j])std::cout<<v;
        std::cout<<" "<<small[j]<<" "<<large[j]<<" "<<depth[j]<<"\n";
    }
    std::cout<<(q<0?"PASS geometry":"single type OK")<<std::endl;
}
