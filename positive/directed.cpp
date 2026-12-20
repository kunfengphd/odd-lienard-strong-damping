// Per-operation enclosure of the positive-branch calculation.
// C++17, IEEE binary64, contraction and fast-math off. No interval libraries.
extern "C" int printf(const char*,...);

extern "C" void exit(int);
using UInt = unsigned long long;
static_assert(sizeof(double)==8 && sizeof(UInt)==8 && __DBL_MANT_DIG__==53
              && __DBL_MAX_EXP__==1024 && __FLT_RADIX__==2, "IEEE binary64 required");
inline void require(bool ok){if(!ok){printf("arithmetic failure\n");exit(2);}}
inline double mind(double x,double y){return x<y?x:y;}
inline double maxd(double x,double y){return x>y?x:y;}
inline double next(double x){
  if(!__builtin_isfinite(x))exit(11);
  if(x==0.)return 0x1p-1074;
  UInt n=__builtin_bit_cast(UInt,x);
  n=(x>0.)?n+1:n-1;
  double y=__builtin_bit_cast(double,n);
  if(!__builtin_isfinite(y))exit(12);
  return y;
}
inline double prev(double x){return -next(-x);}
struct Iv{
  double l,h;
  Iv()=default;
  Iv(double x):l(x),h(x){}
  Iv(double a,double b):l(a),h(b){}
  double point() const{if(l!=h)exit(13);return l;}
};
inline Iv operator+(Iv a,Iv b){return {prev(a.l+b.l),next(a.h+b.h)};}
inline Iv operator-(Iv a,Iv b){return {prev(a.l-b.h),next(a.h-b.l)};}
inline Iv operator*(Iv a,Iv b){
  if(a.l>=0 && b.l>=0)return {prev(a.l*b.l),next(a.h*b.h)};
  double x=a.l*b.l,y=a.l*b.h,z=a.h*b.l,w=a.h*b.h;
  return {prev(mind(mind(x,y),mind(z,w))),next(maxd(maxd(x,y),maxd(z,w)))};
}
inline Iv operator/(Iv a,Iv b){
  if(!(b.l>0))exit(14);
  return {prev(a.l/(a.l>=0?b.h:b.l)),next(a.h/(a.h>=0?b.l:b.h))};
}
inline Iv sq(Iv x){
  double a=x.l*x.l,b=x.h*x.h;
  return {x.l<=0 && x.h>=0 ? 0. : maxd(0.,prev(mind(a,b))),next(maxd(a,b))};
}
inline Iv R(Iv x){
  if(x.l<0.)exit(15);
  if(x.h==0.)return Iv(0.);
  return {maxd(0.,prev(__builtin_sqrt(x.l))),next(__builtin_sqrt(x.h))};
}
inline bool operator<(Iv a,Iv b){return a.point()<b.point();}
inline bool operator<=(Iv a,Iv b){return a.point()<=b.point();}
inline bool operator>(Iv a,Iv b){return a.point()>b.point();}
inline bool operator>=(Iv a,Iv b){return a.point()>=b.point();}
inline bool operator==(Iv a,Iv b){return a.point()==b.point();}
inline Iv mn(Iv a,Iv b){return {mind(a.l,b.l),mind(a.h,b.h)};}
inline Iv mx(Iv a,Iv b){return {maxd(a.l,b.l),maxd(a.h,b.h)};}
inline Iv U(Iv x){return Iv(x.h);}
inline Iv D(Iv x){return Iv(x.l);}
inline Iv P(Iv x){return mx(x,0.);}
inline Iv L(Iv x){return Iv(maxd(0.,x.l));}
void selftest(){
  volatile double s=0x1p-1074;
  require(next(0.)==s && next(-s)==0. && prev(s)==0. && s+s>s);
  require(next(1.)==0x1.0000000000001p0 && prev(1.)==0x1.fffffffffffffp-1);
  require(next(-1.)==-0x1.fffffffffffffp-1 && prev(-1.)==-0x1.0000000000001p0);
  require((Iv(1)/3).l<1./3 && (Iv(1)/3).h>1./3);
  require((Iv(-2,3)*Iv(-4,5)).l<-12 && (Iv(-2,3)*Iv(-4,5)).h>15);
}
Iv lo(Iv x,int m){Iv y=1;for(;m;m>>=1,x=L(x*x))if(m&1)y=L(y*x);return y;}
Iv hi(Iv x,int m){Iv y=1;for(;m;m>>=1,x=U(x*x))if(m&1)y=U(y*x);return y;}
#include "incoming.h"
struct Cell{
 double t; Iv h,H,y,Y,z,Z,Zl,zu,dz,Dz,A,B,b,W,j,r,n,ah,xa,va,um,vm,kv,Q,I,k,K,Kp;
};
static Cell g[100000];
static int nstep;
static double ls;
Iv growL(Iv aa,Iv dz,Iv h,Iv dH){
 Iv z=L(aa+dz);return L(z*L(1-U(dH/(h+z))));
}
Iv growU(Iv aa,Iv dz,Iv h0,Iv dh){
 if(h0==0)return dz;
 return U(dz+aa*U(1-L(dh/(aa+h0))));
}
int hi_m;
bool box(int m,double dl,double du,int mesh){
 // e= h^2/2−d, y/rho=1+e/(m+1), s/ell=(y/rho)^(m+1).
 while(m+2<=hi_m&&m+1<dl) m+=2; 
 int Mx=hi_m;
 Iv d=m+1,dug=Mx+1;
 auto zl=[&](Iv e){return lo(L(1+D(e/d)),m+1);};
 auto zu=[&](Iv e){return hi(U(1+U(e/dug)),Mx+1);};
 auto yl=[&](Iv e){return L(1+D(e/(e<0?d:dug)));};
 auto yu=[&](Iv e){return U(1+U(e/(e<0?dug:d)));};
 auto kl=[&](Iv e){return L(zl(e)/yu(e));};
 int n=0;
 Iv al2=0,al=0,phi=0,BL=0,BU=0;
 bool decreasing=false;
 Iv f=0,F=1e50,ff=-1e40,FF=1e50;
 for(double t=0;;){
  nstep++; require(n<99990);
  Cell &c=g[n];
  c.t=t; c.h=L(R(2*t));c.H=U(R(2*t));
  c.y=yl(t-du); c.Y=yu(t-dl);
  c.z=zl(t-du);c.Z=zu(t-dl);
  c.k=c.z==0?0.:L(c.z/yu(t-du));
  auto powU=[&](int j){
   if(t-dl<=-6) return hi(c.Y,Mx-j); // derivative in m nonnegative
   Iv y=yl(t-dl);require(y>0);
   return U(c.Z/lo(y,j+1));
  };
  c.K=powU(0);c.Kp=U(Mx/dug*powU(1));
  if(n>0){
   Cell &q=g[n-1];
   Iv dh=L(c.h-q.H),dH=U(c.H-q.h),dt=t-q.t;
   Iv dz=L(dt*kl(D((Iv(t)+q.t)*.5-du)));
   Iv Dz=mn(c.Z,U(dt*(c.K+q.K)*.5));
   al=growL(al,dz,c.h,dH);
   al2=n==1?Dz:growU(al2,Dz,q.H,dh);c.ah=U(c.H+al2);
   c.A=L(c.h+al);
   ff=mx(D(c.A-c.Z), D(ff+L(dt/c.ah)));
   FF=mn(U(c.ah-c.z),n==1?1.e50:U(FF+U(dt/q.A)));
   c.um=ff; f=mx(f,ff);
   if(c.z>g[0].Z)F=mn(F,U(FF+U(c.Y*d/(m*L(c.z-g[0].Z)))));
   // B'=h/B−hk, h/B increases
   Iv bv=U(BU-dz);
   BU=mn(c.H,U(.5*bv+U(R(sq(bv)*.25+c.H*dH))));
   if(n==1)BL=L(c.h-Dz);
   else{
    Iv bd=mn(BL,L(1/c.K));
    if(BL>0 && L(sq(BL))>=U(q.H*dH))bd=mx(bd,L(L(BL+q.h*dh/BL)-Dz));
    BL=bd; // also use a free-speed bound below
    BL=mx(BL,L(c.h-U(c.Z-g[0].z)));
   }
   c.b=BL;c.B=BU;
   if(BL>0&&L(BL*c.z)>c.Y)decreasing=true;
   c.r=decreasing?1:0;
   // weighted integral phi=upper on integral (k−k_r)/h^2 dh divided by current y^2
   Iv zeta=powU(2);
   phi=U(phi+dH*zeta/(2*t));
   c.j=phi;c.Dz=Dz;
   require(BL<=BU && BU<1e8 && c.z<=c.Z && c.Y>0 && c.A>=0);
  }
  if(t>=du+6.0)break;
  t=maxd(t+1./mesh,du-24.);
  ++n;
 }
 Cell &e=g[n];
 
 // Recover the slope normalization C using the limiting speed.
 Iv C=U(F+g[0].Z),alf=U(m/d/d);
 Iv vmax=1e60;
 if(g[0].y>0) vmax=U(F*F*Mx/(dug*g[0].y));
 ls=0;
 if(F<=0||vmax<=1)return true;
 if(e.um<=0||n<2||F>=1e20||!(F>=f)||f<.001)return false;
 // use the normalization n_+=exp integral A^{-2}
 Iv eta=U(e.Y*d/((2*d-1)*sq(e.z)));
 if(!(eta<1))return false;
 e.n=U(1/L(1-eta));
 for(int i=n-1;i>0;--i){
  Cell &c=g[i];
  Iv q=U((g[i+1].t-c.t)/sq(c.A));
  c.n=U((F+c.Z)/c.A);
  if(q<1)c.n=mn(c.n,U(g[i+1].n/L(1-q)));
 }
 bool valid=true;Iv ia=1,iA=1,jb=1,jB=1,Int=0;
 g[0].va=g[0].vm=1;
 for(int i=1;i<=n;i++){
   Cell &c=g[i], &o=g[i-1];
   Iv dH=U(c.H-o.h),dh=L(c.h-o.H);
   Iv mid=L((o.h+c.h)*.5);
   Iv ym=D(L(sq(mid)*.5)-du);
   Iv kI=L(dh*kl(ym));
   Iv KI=U(.5*dH*(o.K+c.K));
   if(i>1) KI=mn(KI,U(c.Dz/o.h));
   auto exL=[](Iv x){x=mn(x,1.);return L(1+x*(1+x*(.5+x*(Iv(1)/6+x/24))));};
   auto exU=[](Iv x){if(x>1)return Iv(1.e80);return U(1+x*(1+x*(.5+x*(Iv(1)/6+x/(24*L(1-U(x/5)))))));};
   ia=mn(1.e9,L(ia*exL(L(kI*c.h/c.ah))));
   iA=mn(1.e80,U(iA*exU(U(KI*(i==1?1:o.H/o.A)))));
   if(iA>1.e20)valid=false;
   if(c.b<=0 || U(KI*c.H/c.b)>1)jb=0;else jb=L(jb/exU(U(KI*c.H/c.b)));
   jB=mn(1.,U(jB/exL(L(kI*(i==1?1:o.h/o.B)))));
   c.va=jB;
   Iv um=U(iA*c.H/c.A);
   c.vm=mn(o.vm,c.b>0?U(jB*c.H/c.b):1.);
   c.kv=L(c.k/c.H);
   Iv kI1=U(.5*dH*(o.Kp+c.Kp));
   Int=U(Int+kI1*(um+o.vm));
   
   c.Q=!valid?1.e80:P(U(Int-L(c.kv*L(mx(1.,L(ia*c.h/c.ah))+L(jb*c.h/c.B)))));
   C=mn(C,U((F+c.Z)/ia)); C=mn(C,U(c.ah*c.n/ia));
 }
 Iv ent=0,M=0;
 for(int i=1;i<=n;i++){
  Cell &c=g[i], &o=g[i-1];
  Iv EE=1e55,E1=1e55;
  if(c.b>1e-20){
   Iv Rb=U(c.H/c.b);
   EE=U(F*C*(F+c.Z)*(1+Rb*Rb)*c.j);
   E1=U(EE*c.Y*c.Y);
   
  }
  if(o.y>1e-20 && c.Q<1.e18){
    Iv q=U(C*o.va*P(U(U(F*C*c.Q)-L(o.z/(F+o.z)))));
    E1=mn(E1,q); EE=mn(EE,U(q/sq(o.y)));
  }
  if(i>1&&o.y>1e-20&&o.b>1e-20&&c.b>1e-20&&o.A>1e-20){
   Iv v=U(o.vm*C/o.h),u=o.n,xi=U(U(u-1)+F*U(U(sq(u))-1)/o.A);
   Iv ant=U(F*sq(v)),bm=mn(o.b,c.b);
   Iv g1=U(M+U(P(U(ant-M))*mn(1.,U(c.Dz/bm)))+c.Dz*xi);
   E1=mn(E1,g1);EE=mn(EE,U(g1/sq(o.y)));
  }
  if(!(EE<1e50&&E1<1e50))return false;
  ent=U(ent+EE*(c.t-o.t)); M=E1;
  if(c.r>0&&c.z>1e-16&&c.A>0&&c.y>0){
   Iv tailU=U(c.vm*C/c.h);
   Iv loss=U(U(M+U(c.Z-c.A))+U(F*sq(c.n)));
   Iv tail=U(c.B/(c.z*c.y)*(F*sq(tailU)+loss));
   Iv total=U(alf*F*(ent+tail));
   // at positive f we may use the cutoff estimate
   Iv theta=U(c.Y*d/((2*d-1)*sq(c.z)));
   Iv vlow=0;
   if(theta<1&&c.um>=0){
    Iv excess=U(theta*c.Z*d/(m*L(1-theta)));
    Iv mass=L(D(D(f+g[0].z)-excess)-U(c.B*tailU));
    vlow=L(f*D(L(m*mass/(d*c.Y))-g[0].K));
   }
   Iv target=mn(mx(1,vlow),incoming(mx(1,vlow).point(),m));
   if(total<L(target*(31./32.))){ls=U(total/target).point();return true;}
  }
  if(D(alf*F*ent)>4.5)return false;
 }
 return false;
}
static int nleaf; static double mxratio;
void split(int m,double a,double b,int mesh){
 if(a>hi_m+1)return;
 if(box(m,a,b,mesh)){
  nleaf++; mxratio=maxd(mxratio,ls);return;
 }
 if(b-a<1./8&&mesh<64)mesh*=2;
 if(b-a<1./64&&mesh<512)mesh*=2;
 if(b-a<1./32&&m<hi_m){
   int save=hi_m,mid=m+2*((save-m)/4);
   hi_m=mid;split(m,a,b,mesh);
   hi_m=save;split(mid+2,a,b,mesh);return;
 }
 if(b-a<1./4096){printf("failure d %.9g %.9g\n",a,b);exit(1);}
 double x=(a+b)*.5;
 split(m,a,x,mesh);split(m,x,b,mesh);
}
int main(){
 selftest();
 int total=0,steps=0;
 for(int m=16;m<=998;){
   hi_m=int(mind(998,m+(m<26?0:m<64?4:m/8/2*2)));
   nleaf=nstep=0;mxratio=0;
   for(double x=-.75;x<hi_m+1;x+=.25)split(m,x,mind(hi_m+1,x+.25),16);
   printf("m=%d..%d boxes=%d cells=%d max ratio=%.7f\n",m,hi_m,nleaf,nstep,mxratio);
   total+=nleaf;steps+=nstep;
   m=hi_m+2;
 }
 printf("All even orders 16 to 998 passed: %d boxes, %d nodes including retries.\n",total,steps);
}

