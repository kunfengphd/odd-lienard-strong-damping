// Binary64 round to nearest, no fusion or reassociation. See text.
extern "C" int printf(const char*,...);

extern "C" void exit(int);
inline double mn(double x,double y){return x<y?x:y;}
inline double mx(double x,double y){return x>y?x:y;}
inline double sq(double x){return x*x;}
inline double U(double x){if(!(x<1.e260&&x> -1.e260))exit(11);return x+(x<0?-x:x)*0x1p-46+1.e-120;}
inline double D(double x){if(!(x<1.e260&&x> -1.e260))exit(12);return x-(x<0?-x:x)*0x1p-46-1.e-120;}
inline double P(double x){return mx(x,0);}
inline double L(double x){return P(D(x));}
inline double R(double x){return __builtin_sqrt(x);}
void require(bool ok){if(!ok){printf("arithmetic failure\n");exit(2);}}
double lo(double x,int m){double y=1;for(;m;m>>=1,x=L(x*x))if(m&1)y=L(y*x);return y;}
double hi(double x,int m){double y=1;for(;m;m>>=1,x=U(x*x))if(m&1)y=U(y*x);return y;}
#include "incoming.h"
struct Cell{
 double t,h,H,y,Y,z,Z,Zl,zu,dz,Dz,A,B,b,W,j,r,n,ah,xa,va,um,vm,kv,Q,I,k,K,Kp;
};
static Cell g[100000];
static int nstep;
static double ls;
double growL(double aa,double dz,double h,double dH){
 double z=L(aa+dz);return L(z*L(1-U(dH/(h+z))));
}
double growU(double aa,double dz,double h0,double dh){
 if(h0==0)return dz;
 return U(dz+aa*U(1-L(dh/(aa+h0))));
}
int hi_m;
bool box(int m,double dl,double du,int mesh){
 // e= h^2/2−d, y/rho=1+e/(m+1), s/ell=(y/rho)^(m+1).
 while(m+2<=hi_m&&m+1<dl) m+=2; 
 int Mx=hi_m;
 double d=m+1,dug=Mx+1;
 auto zl=[&](double e){return lo(L(1+D(e/d)),m+1);};
 auto zu=[&](double e){return hi(U(1+U(e/dug)),Mx+1);};
 auto yl=[&](double e){return L(1+D(e/(e<0?d:dug)));};
 auto yu=[&](double e){return U(1+U(e/(e<0?dug:d)));};
 auto kl=[&](double e){return L(zl(e)/yu(e));};
 int n=0;
 double al2=0,al=0,phi=0,BL=0,BU=0;
 bool decreasing=false;
 double f=0,F=1e50,ff=-1e40,FF=1e50;
 for(double t=0;;){
  nstep++; require(n<99990);
  Cell &c=g[n];
  c.t=t; c.h=L(R(2*t));c.H=U(R(2*t));
  c.y=yl(t-du); c.Y=yu(t-dl);
  c.z=zl(t-du);c.Z=zu(t-dl);
  c.k=c.z==0?0.:L(c.z/yu(t-du));
  auto powU=[&](int j){
   if(t-dl<=-6) return hi(c.Y,Mx-j); // derivative in m nonnegative
   double y=yl(t-dl);require(y>0);
   return U(c.Z/lo(y,j+1));
  };
  c.K=powU(0);c.Kp=U(Mx/dug*powU(1));
  if(n>0){
   Cell &q=g[n-1];
   double dh=L(c.h-q.H),dH=U(c.H-q.h),dt=t-q.t;
   double dz=L(dt*kl(D((t+q.t)*.5-du)));
   double Dz=mn(c.Z,U(dt*(c.K+q.K)*.5));
   al=growL(al,dz,c.h,dH);
   al2=n==1?Dz:growU(al2,Dz,q.H,dh);c.ah=U(c.H+al2);
   c.A=L(c.h+al);
   ff=mx(D(c.A-c.Z), D(ff+L(dt/c.ah)));
   FF=mn(U(c.ah-c.z),n==1?1.e50:U(FF+U(dt/q.A)));
   c.um=ff; f=mx(f,ff);
   if(c.z>g[0].Z)F=mn(F,U(FF+U(c.Y*d/(m*L(c.z-g[0].Z)))));
   // B'=h/B−hk, h/B increases
   double bv=U(BU-dz);
   BU=mn(c.H,U(.5*bv+U(R(sq(bv)*.25+c.H*dH))));
   if(n==1)BL=L(c.h-Dz);
   else{
    double bd=mn(BL,L(1/c.K));
    if(BL>0 && L(sq(BL))>=U(q.H*dH))bd=mx(bd,L(L(BL+q.h*dh/BL)-Dz));
    BL=bd; // also use a free-speed bound below
    BL=mx(BL,L(c.h-U(c.Z-g[0].z)));
   }
   c.b=BL;c.B=BU;
   if(BL>0&&L(BL*c.z)>c.Y)decreasing=true;
   c.r=decreasing?1:0;
   // weighted integral phi=upper on integral (k−k_r)/h^2 dh divided by current y^2
   double zeta=powU(2);
   phi=U(phi+dH*zeta/(2*t));
   c.j=phi;c.Dz=Dz;
   require(BL<=BU && BU<1e8 && c.z<=c.Z && c.Y>0 && c.A>=0);
  }
  if(t>=du+6.0)break;
  t=mx(t+1./mesh,du-24.);
  ++n;
 }
 Cell &e=g[n];
 
 // Recover the slope normalization C using the limiting speed.
 double C=U(F+g[0].Z),alf=U(m/d/d);
 double vmax=1e60;
 if(g[0].y>0) vmax=U(F*F*Mx/(dug*g[0].y));
 ls=0;
 if(F<=0||vmax<=1)return true;
 if(e.um<=0||n<2||F>=1e20||!(F>=f)||f<.001)return false;
 // use the normalization n_+=exp integral A^{-2}
 double eta=U(e.Y*d/((2*d-1)*sq(e.z)));
 if(!(eta<1))return false;
 e.n=U(1/L(1-eta));
 for(int i=n-1;i>0;--i){
  Cell &c=g[i];
  double q=U((g[i+1].t-c.t)/sq(c.A));
  c.n=U((F+c.Z)/c.A);
  if(q<1)c.n=mn(c.n,U(g[i+1].n/L(1-q)));
 }
 bool valid=true;double ia=1,iA=1,jb=1,jB=1,Int=0;
 g[0].va=g[0].vm=1;
 for(int i=1;i<=n;i++){
   Cell &c=g[i], &o=g[i-1];
   double dH=U(c.H-o.h),dh=L(c.h-o.H);
   double mid=L((o.h+c.h)*.5);
   double ym=D(L(sq(mid)*.5)-du);
   double kI=L(dh*kl(ym));
   double KI=U(.5*dH*(o.K+c.K));
   if(i>1) KI=mn(KI,U(c.Dz/o.h));
   auto exL=[](double x){x=mn(x,1.);return L(1+x*(1+x*(.5+x*(1./6+x/24))));};
   auto exU=[](double x){if(x>1)return 1.e80;return U(1+x*(1+x*(.5+x*(1./6+x/(24*L(1-U(x/5)))))));};
   ia=mn(1.e9,L(ia*exL(L(kI*c.h/c.ah))));
   iA=mn(1.e80,U(iA*exU(U(KI*(i==1?1:o.H/o.A)))));
   if(iA>1.e20)valid=false;
   if(c.b<=0 || U(KI*c.H/c.b)>1)jb=0;else jb=L(jb/exU(U(KI*c.H/c.b)));
   jB=mn(1.,U(jB/exL(L(kI*(i==1?1:o.h/o.B)))));
   c.va=jB;
   double um=U(iA*c.H/c.A);
   c.vm=mn(o.vm,c.b>0?U(jB*c.H/c.b):1.);
   c.kv=L(c.k/c.H);
   double kI1=U(.5*dH*(o.Kp+c.Kp));
   Int=U(Int+kI1*(um+o.vm));
   
   c.Q=!valid?1.e80:P(U(Int-L(c.kv*L(mx(1.,L(ia*c.h/c.ah))+L(jb*c.h/c.B)))));
   C=mn(C,U((F+c.Z)/ia)); C=mn(C,U(c.ah*c.n/ia));
 }
 double ent=0,M=0;
 for(int i=1;i<=n;i++){
  Cell &c=g[i], &o=g[i-1];
  double EE=1e55,E1=1e55;
  if(c.b>1e-20){
   double Rb=U(c.H/c.b);
   EE=U(F*C*(F+c.Z)*(1+Rb*Rb)*c.j);
   E1=U(EE*c.Y*c.Y);
   
  }
  if(o.y>1e-20 && c.Q<1.e18){
    double q=U(C*o.va*P(U(U(F*C*c.Q)-L(o.z/(F+o.z)))));
    E1=mn(E1,q); EE=mn(EE,U(q/sq(o.y)));
  }
  if(i>1&&o.y>1e-20&&o.b>1e-20&&c.b>1e-20&&o.A>1e-20){
   double v=U(o.vm*C/o.h),u=o.n,xi=U(U(u-1)+F*U(U(sq(u))-1)/o.A);
   double ant=U(F*sq(v)),bm=mn(o.b,c.b);
   double g1=U(M+U(P(U(ant-M))*mn(1.,U(c.Dz/bm)))+c.Dz*xi);
   E1=mn(E1,g1);EE=mn(EE,U(g1/sq(o.y)));
  }
  if(!(EE<1e50&&E1<1e50))return false;
  ent=U(ent+EE*(c.t-o.t)); M=E1;
  if(c.r>0&&c.z>1e-16&&c.A>0&&c.y>0){
   double tailU=U(c.vm*C/c.h);
   double loss=U(U(M+U(c.Z-c.A))+U(F*sq(c.n)));
   double tail=U(c.B/(c.z*c.y)*(F*sq(tailU)+loss));
   double total=U(alf*F*(ent+tail));
   // at positive f we may use the cutoff estimate
   double theta=U(c.Y*d/((2*d-1)*sq(c.z)));
   double vlow=0;
   if(theta<1&&c.um>=0){
    double excess=U(theta*c.Z*d/(m*L(1-theta)));
    double mass=L(D(D(f+g[0].z)-excess)-U(c.B*tailU));
    vlow=L(f*D(L(m*mass/(d*c.Y))-g[0].K));
   }
   double target=mn(mx(1,vlow),incoming(mx(1,vlow),m));
   if(total<L(target*(31./32.))){ls=U(total/target);return true;}
  }
  if(alf*F*ent>4.5)return false;
 }
 return false;
}
static int nleaf; static double mxratio;
void split(int m,double a,double b,int mesh){
 if(a>hi_m+1)return;
 if(box(m,a,b,mesh)){
  nleaf++; mxratio=mx(mxratio,ls);return;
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
 int total=0,steps=0;
 for(int m=16;m<=998;){
   hi_m=int(mn(998,m+(m<26?0:m<64?4:m/8/2*2)));
   nleaf=nstep=0;mxratio=0;
   for(double x=-.75;x<hi_m+1;x+=.25)split(m,x,mn(hi_m+1,x+.25),16);
   printf("m=%d..%d boxes=%d cells=%d max ratio=%.7f\n",m,hi_m,nleaf,nstep,mxratio);
   total+=nleaf;steps+=nstep;
   m=hi_m+2;
 }
 printf("All even orders 16 to 998 passed: %d boxes, %d nodes including retries.\n",total,steps);
}