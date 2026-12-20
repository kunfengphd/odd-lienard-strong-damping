// C++17. IEEE binary64, round to nearest, no fast math or contraction.
extern "C" int printf(const char*,...);
extern "C" void exit(int);
void require(bool p,int n){if(!p){printf("FAILED %d\n",n);exit(1);}}
double mn(double a,double b){return a<b?a:b;}
double mx(double a,double b){return a>b?a:b;}
double abs1(double a){return a<0?-a:a;}
double dn(double x){require(abs1(x)<1e250,2);return x-(abs1(x)*0x1p-50+1e-140);}
double up(double x){require(abs1(x)<1e250,3);return x+(abs1(x)*0x1p-50+1e-140);}
struct I{
 double a,b;
 I():a(0),b(0){} I(double x):a(x),b(x){} I(double l,double h):a(l),b(h){}
 double mag() const{return mx(abs1(a),abs1(b));}
 bool in(I q)const{return q.a<=a&&b<=q.b;}
 bool ok()const{return a<=b&&a>=-1e40&&b<=1e40;}
};
I hull(I x,I y){return {mn(x.a,y.a),mx(x.b,y.b)};}
I operator+(I x,I y){return {dn(x.a+y.a),up(x.b+y.b)};}
I meet(I a,I b){ I v(mx(a.a,b.a),mn(a.b,b.b)); require(v.ok(),7);return v;}
I operator-(I x){return {-x.b,-x.a};}
I operator-(I x,I y){return x+(-y);}
I operator*(I x,I y){
 double a=x.a*y.a,b=x.a*y.b,c=x.b*y.a,d=x.b*y.b;
 return {dn(mn(mn(a,b),mn(c,d))),up(mx(mx(a,b),mx(c,d)))};
}
I operator*(I x,double z){return z>=0?I(dn(x.a*z),up(x.b*z)):I(dn(x.b*z),up(x.a*z));}
I rec(I x){require(x.a>0,1);return {dn(1/x.b),up(1/x.a)};}
I operator/(I x,I y){return x*rec(y);}
I pm(double x){return {-x,x};}
const int N=9;
template<int D> struct J{
 I f[D+1];
 I &operator[](int i){return f[i];}
};
template<int D> J<D> operator+(J<D> a,J<D> b){for(int i=0;i<=D;i++)a[i]=a[i]+b[i];return a;}
template<int D> J<D> operator-(J<D> a,J<D> b){for(int i=0;i<=D;i++)a[i]=a[i]-b[i];return a;}
template<int D> J<D> operator*(J<D> a,I c){for(int i=0;i<=D;i++)a[i]=a[i]*c;return a;}
template<int D> J<D> operator*(J<D> a,double c){for(int i=0;i<=D;i++)a[i]=a[i]*c;return a;}
template<int D> J<D> operator*(J<D> a,J<D> b){
 J<D> c;
 for(int i=0;i<=D;i++){
   c[i]=a[0]*b[i];for(int j=1;j<=i;j++)c[i]=c[i]+a[j]*b[i-j];
 }return c;
}
template<int D> J<D> inv(J<D> a){
 J<D> b;b[0]=rec(a[0]);
 for(int i=1;i<=D;i++){I x=a[i]*b[0];for(int j=1;j<i;j++)x=x+a[j]*b[i-j];b[i]=-x*b[0];}return b;
}
template<int D> J<D> conv(J<D>*a,J<D>*b,int i){
 J<D> u=a[0]*b[i];for(int k=1;k<=i;k++)u=u+a[k]*b[i-k];return u;
}
template<int D> J<D> iconv(J<D>*a,J<D>*b,int i){
 if(!i)return inv(a[0]);
 J<D> u=a[i]*b[0];for(int k=1;k<i;k++)u=u+a[k]*b[i-k];return b[0]*u*(-1.);
}
template<int D> struct S{
 J<D> f[3];J<D>&operator[](int i){return f[i];}
};
// A: flow in v up to 4. x[v], J[v] where J = integral y^14/A dy.
struct Pos{
 static const int D=5,n=2;
 static bool series(I t,I,S<5> w,J<5> a[3][N+1]){
  J<5> p[N],g[N],g2[N],g23[N],g24[N],b[N],q[N];auto x=a[0];
  x[0]=w[0];a[1][0]=w[1];
  for(int i=0;i<N;i++){
    g[i]=conv(x,x,i);g2[i]=conv(g,g,i);g23[i]=conv(g2,g2,i);g24[i]=conv(g2,g,i);p[i]=conv(g23,g24,i);
    b[i]=p[i]*t;if(i)b[i]=b[i]+p[i-1];else b[i][0]=b[i][0]+1.;
    if(!i&&b[0][0].a<=0)return false;
    q[i]=iconv(b,q,i);
    x[i+1]=(q[i]*t+(i?q[i-1]:J<5>()))*rec(i+1.);
    a[1][i+1]=conv(p,q,i)*rec(i+1.);
  }return true;
 }
 static void lead(I v,I,S<5> w,double h,S<5>& z){
  auto x=w[0];I y=x[0],T=y*y*y*y*y*y*y*y*y*y*y*y*y,U=y*y*y*y*y*y*y*y*y*y*y*y,V=y*y*y*y*y*y*y*y*y*y*y,H=1.+v*T*y,F=v/H,L=1.-14.*T*F*F*h;
  if(L.a<=0)return;
  auto val=[&](I y){return y+v*h/(1.+v*y*y*y*y*y*y*y*y*y*y*y*y*y*y);};
  z[0][0]=I(val(x[0].a).a,val(x[0].b).b);
  I b=-91.*U*F*F+196.*T*T*F*F*F;
  I c=-364.*V*F*F+2548.*U*T*F*F*F-2744.*T*T*T*F*F*F*F;
  z[0][1]=x[1]*L;
  z[0][2]=x[2]*L+h*b*x[1]*x[1];
  z[0][3]=x[3]*L+h*(2.*b*x[1]*x[2]+c*x[1]*x[1]*x[1]);
 }
};
// A tail. Independent t=1-(4/v)^(1/15), unknowns D,G,J-log(v).
struct Far{
 static const int D=5,n=3;
 static bool series(I t,I,S<5>w,J<5>a[3][N+1]){
  J<5> b[N],q[N],l[N],u[N],u2[N],u23[N],u24[N];I z[30][30];
  z[0][0]=1;
  for(int i=1;i<=29;i++)for(int k=0;k<=i;k++)
   z[i][k]=z[i-1][k]*(1.-t)-(k?z[i-1][k-1]:I());
  for(int j=0;j<3;j++)a[j][0]=w[j];
  for(int i=0;i<N;i++){
   u[i]=conv(a[1],a[1],i);u2[i]=conv(u,u,i);u23[i]=conv(u2,u2,i);u24[i]=conv(u2,u,i);b[i]=conv(u23,u24,i)*4.;if(i<=29)b[i][0]=b[i][0]+z[29][i];
   if(!i&&b[0][0].a<=0)return false;
   q[i]=iconv(b,q,i);
   J<5> f,g,l0;
   for(int k=0;k<=i&&k<=28;k++){
    if(k<=13)f=f+q[i-k]*z[13][k];
    g=g+q[i-k]*z[28][k];
    l0=l0-a[1][i-k]*z[28][k];
    if(k<=14)l0=l0+a[0][i-k]*(z[14][k]*60.);
   }l[i]=l0;
   a[0][i+1]=f*(I(60.)/I(i+1.));
   a[1][i+1]=conv(l,q,i)*rec(i+1.);
   a[2][i+1]=g*(I(-15.)/I(i+1.));
  }return true;
 }
 static void lead(I,I,S<5>,double,S<5>&){}
};
// B in t=y-r or t=y. E=exp(-J), K'=-14y^13 E/B. Jets in -r.
template<bool fixed> struct Neg{
 static const int D=4,n=3;
 static bool series(I t,I r,S<4>w,J<4>a[3][N+1]){
  J<4> q[N],p[N],s,Q[15],m[14];
  s[0]=fixed?t:r+t;s[1]=fixed?0.:-1.;Q[14][0]=1.;Q[13]=s*14.;Q[12]=s*s*91.;Q[11]=s*s*s*364.;Q[10]=s*s*s*s*1001.;Q[9]=s*s*s*s*s*2002.;Q[8]=s*s*s*s*s*s*3003.;Q[7]=s*s*s*s*s*s*s*3432.;Q[6]=s*s*s*s*s*s*s*s*3003.;Q[5]=s*s*s*s*s*s*s*s*s*2002.;Q[4]=s*s*s*s*s*s*s*s*s*s*1001.;Q[3]=s*s*s*s*s*s*s*s*s*s*s*364.;Q[2]=s*s*s*s*s*s*s*s*s*s*s*s*91.;Q[1]=s*s*s*s*s*s*s*s*s*s*s*s*s*14.;Q[0]=s*s*s*s*s*s*s*s*s*s*s*s*s*s*1.;
  for(int j=0;j<14;j++)m[j]=Q[j+1]*(j+1.);
  for(int j=0;j<3;j++)a[j][0]=w[j];
  if(w[0][0].a<=0)return false;
  for(int i=0;i<N;i++){
   q[i]=iconv(a[0],q,i);
   p[i]=conv(a[1],q,i);
   J<4> z,g;
   for(int k=0;k<=i&&k<=14;k++){
     z=z-Q[k]*p[i-k];
     if(k<14)g=g-m[k]*p[i-k];
   }
   auto j=q[i];if(i<=14)j=j-Q[i];
   a[0][i+1]=j*rec(i+1.);
   a[1][i+1]=z*rec(i+1.);
   a[2][i+1]=g*rec(i+1.);
  }return true;
 }
 static void lead(I t,I r,S<4>w,double h,S<4>&z){
  auto x=w[0],e=w[1];I y=fixed?t:r+t,q=y*y*y*y*y*y*y*y*y*y*y*y*y*y,m1=14.*y*y*y*y*y*y*y*y*y*y*y*y*y,m2=91.*y*y*y*y*y*y*y*y*y*y*y*y,f=rec(x[0]),l=1.-f*f*h;
  if(l.a<0)return; if(fixed){m1=0;m2=0;}
  auto fn=[&](I u){return u+h*(rec(u)-q);};
  z[0][0]=I(fn(x[0].a).a,fn(x[0].b).b);
  z[0][1]=x[1]*l+m1*h;
  z[0][2]=x[2]*l+h*(f*f*f*x[1]*x[1]-m2);
  I k=1.-q*f*h,m=(m1*f+q*x[1]*f*f)*h;
  z[1][0]=k*e[0];
  z[1][1]=k*e[1]+m*e[0];
  z[1][2]=k*e[2]+m*e[1]-h*e[0]*(m2*f+m1*x[1]*f*f+q*f*f*(x[1]*x[1]*f-x[2]));
  auto ix=inv(x);J<4> Q;Q[0]=q;Q[1]=-m1;Q[2]=m2;if(!fixed){Q[3]=y*y*y*y*y*y*y*y*y*y*y*(-364.);Q[4]=y*y*y*y*y*y*y*y*y*y*1001.;}
  auto coeff=Q*ix;
  for(int i=3;i<=4;i++){
    I invs,es;
    for(int a=1;a<i;a++)invs=invs+x[a]*ix[i-a];
    for(int a=1;a<=i;a++)es=es+e[i-a]*coeff[a];
    z[0][i]=l*x[i]-h*(f*invs+Q[i]);z[1][i]=k*e[i]-h*es;
  }
 }
};
// Peak B at z=sqrt(2t)=1/512. Solve z a'=1/a-a-z y^14.
S<4> start(I r){
 constexpr int K=36;J<4> a[K+1],b[K+1],e[K+1],p[K+1],g[K+1],s;
 a[0][0]=e[0][0]=b[0][0]=1.;s[0]=r;s[1]=-1.;J<4> Q[15],m[14];Q[14][0]=1.;Q[13]=s*14.;Q[12]=s*s*91.;Q[11]=s*s*s*364.;Q[10]=s*s*s*s*1001.;Q[9]=s*s*s*s*s*2002.;Q[8]=s*s*s*s*s*s*3003.;Q[7]=s*s*s*s*s*s*s*3432.;Q[6]=s*s*s*s*s*s*s*s*3003.;Q[5]=s*s*s*s*s*s*s*s*s*2002.;Q[4]=s*s*s*s*s*s*s*s*s*s*1001.;Q[3]=s*s*s*s*s*s*s*s*s*s*s*364.;Q[2]=s*s*s*s*s*s*s*s*s*s*s*s*91.;Q[1]=s*s*s*s*s*s*s*s*s*s*s*s*s*14.;Q[0]=s*s*s*s*s*s*s*s*s*s*s*s*s*s*1.;
  for(int j=0;j<=14;j++){Q[j]=Q[j]*(1./(1<<j));if(j)m[j-1]=Q[j]*(2.*j);}
 for(int i=0;i<K;i++){
  p[i]=conv(e,b,i);
  J<4> u;
  for(int j=1;j<=i;j++)u=u-a[j]*b[i+1-j];
  J<4> w,h,v;
  for(int k=0;k<=14&&2*k<=i;k++){w=w+Q[k]*p[i-2*k];if(k<14)h=h+m[k]*p[i-2*k];if(2*k==i)v=Q[k];}
  a[i+1]=(u-v)*rec(i+3.);
  b[i+1]=u-a[i+1];
  e[i+1]=w*(rec(i+1.)*(-1.));
  g[i+1]=h*(rec(i+1.)*(-1.));
 }
 S<4> out;for(int i=K;i>=0;i--){
  out[0]=out[0]*(1./512)+a[i];out[1]=out[1]*(1./512)+e[i];out[2]=out[2]*(1./512)+g[i];
 }
 for(int j=0;j<3;j++)for(int i=0;i<=4;i++)out[j][i]=out[j][i]+pm(1e-15);
 out[0]=out[0]*(1./512);return out;
}

int steps=0;
template<int d> void refine(S<d>&z,S<d> const0,int n,I range){
  for(int j=0;j<n;j++)for(int k=d-1;k>=0;k--)
     z[j][k]=meet(z[j][k],const0[j][k]+z[j][k+1]*(k+1.)*range);
}
template<class Equ> bool advance(S<Equ::D>&w,S<Equ::D>&c,I r,double from,double end,double bound){
 const int d=Equ::D,n=Equ::n;using Jet=J<d>;
 Jet a[3][N+1],mid[3][N+1],b[3][N+1];
 double t=from,h=bound;
 I r0=(r.a+r.b)*.5,range=r-r0;
 while(t<end){
  h=mn(h,end-t);steps++;
  if(!Equ::series(t,r,w,a)||!Equ::series(t,r0,c,mid))return false;
  if constexpr(d==4){
    double v=w[0][0].a;
    while(h>.22*v*v)h*=.5;
  }
  for(;;){
   if(h<0x1p-24)return false;
   require(h<=.125&&h*0x1p26==int(h*0x1p26),4);
   S<d> z,y,box;
   for(int j=0;j<n;j++){z[j]=w[j]+a[j][1]*h;y[j]=c[j]+mid[j][1]*h;}
   Equ::lead(t,r,w,h,z);
   Equ::lead(t,r0,c,h,y);
   I pw=1;for(int i=0;i<N;i++)pw=pw*h;
   bool ok=true;
   for(int j=0;j<n;j++)for(int k=0;k<=d;k++){
     I e,f;
     for(int i=N-1;i>=2;i--){e=a[j][i][k]+e*h;f=mid[j][i][k]+f*h;}
     z[j][k]=z[j][k]+e*(h*h);
     y[j][k]=y[j][k]+f*(h*h);
     I g;
     for(int i=N-1;i>=1;i--)g=a[j][i][k]+g*I(0,h);
     double radius=mx(2e-14*(1+w[j][k].mag()),mx(g.mag()*h*.005,4*pw.b*a[j][N][k].mag()));
     box[j][k]=w[j][k]+g*I(0,h)+pm(radius);
     if(!box[j][k].ok())ok=false;
   }
   if(ok&&Equ::series(I(t,t+h),r,box,b)){
    for(int j=0;j<n;j++)for(int k=0;k<=d;k++){
     I tail=b[j][N][k]*I(0,pw.b);
     I g;
     for(int i=N-1;i>=1;i--)g=a[j][i][k]+g*I(0,h);
     I test=w[j][k]+g*I(0,h)+tail;
     if(!(box[j][k].a<test.a&&test.b<box[j][k].b)||!test.ok())ok=false;
     z[j][k]=z[j][k]+b[j][N][k]*pw;
     y[j][k]=y[j][k]+b[j][N][k]*pw;
     if(!z[j][k].ok()||!y[j][k].ok())ok=false;
    }
    if(ok){
       refine(z,y,n,range);
       for(int j=0;j<n;j++)for(int k=0;k<=d;k++)y[j][k]=meet(y[j][k],z[j][k]);
       w=z;c=y;t+=h;if(h<bound)h*=2;break;
    }
   }
   h*=.5;
  }
 }
 return true;
}
S<5> farStart(S<5>a){
 S<5>b;
 b[0]=J<5>()-a[0]*a[0]*a[0]*a[0]*a[0]*a[0]*a[0]*a[0]*a[0]*a[0]*a[0]*a[0]*a[0]*a[0]*a[0]*rec(15.);b[0][0]=4.+b[0][0];
 b[1]=a[0];b[2]=a[1];
 return b;
}

// Enclose all jets on the short interval containing the switch to fixed y.
bool change(S<4>&w,I r,double radius){
  S<4> box=w;J<4> a[3][N+1];
  I delta=pm(radius),t=.125+delta;
  for(int pass=0;pass<14;pass++){
    if(!Neg<false>::series(t,r,box,a))return false;
    bool ok=true;
    for(int j=0;j<3;j++)for(int i=0;i<=4;i++){
      I inc=a[j][1][i]*delta,trial=w[j][i]+inc;
      if(!(box[j][i].a<trial.a&&trial.b<box[j][i].b)){
        ok=false;
        box[j][i]=hull(box[j][i],w[j][i]+pm(1.25*inc.mag()+1.e-12*(1+w[j][i].mag())));
      }
    }
    if(ok){
      for(int j=0;j<3;j++)for(int i=0;i<=4;i++){
       w[j][i]=a[j][0][i];
       for(int k=1;k<=i;k++)w[j][i]=w[j][i]+a[j][k][i-k];
      }
      return true;
    }
  }
  return false;
}
bool compute(I r,I &F,I &W,I &P,I &Q){
 I r0=(r.a+r.b)*.5,range=r-r0;
 S<5> a;
 a[0][0]=r;a[0][1]=-1.; auto a0=a;a0[0][0]=r0;
 if(!advance<Pos>(a,a0,r,0,4,.125))return false;
 auto b=farStart(a),b0=farStart(a0);
 refine(b,b0,3,range);
 if(!advance<Far>(b,b0,r,0,1,.03125))return false;
 auto f=b[0],j=b[2];F=f[0];
 auto c=start(r),c0=start(r0);
 refine(c,c0,3,range);
 if(!advance<Neg<false>>(c,c0,r,1./524288,.125,.0625))return false;
 if(!change(c,r,(r.b-r.a)*.5)||!change(c0,r0,0))return false;
 refine(c,c0,3,range);
 if(!advance<Neg<true>>(c,c0,r,r0.a+.125,1.359375,.0625))return false;
 I y=1.359375;
 if(!(c[0][0].a>up(0.0075)&&c[0][0].b<dn(0.0245)&&c[0][1].mag()<1&&c[0][2].mag()<10))return false;
 for(int i=0;i<=2;i++)if(c[1][i].mag()>dn(1e-14))return false;
 if(f[1].a<=0)return false;
 I a2=r*r,d=j[1]+c[2][0]+a2*a2*a2*a2*a2*a2*a2*a2*a2*a2*a2*a2*a2*a2+pm(up(.0001)),e=2.*j[2]+c[2][1]-28.*a2*a2*a2*a2*a2*a2*a2*a2*a2*a2*a2*a2*a2*r+pm(up(.0001)),g=6.*j[3]+2.*c[2][2]+756.*a2*a2*a2*a2*a2*a2*a2*a2*a2*a2*a2*a2*a2+pm(up(.0001));
 I u=f[1],v=f[2]*2.,h=f[3]*6.;
 W=-d/u;P=(-e-W*v)/(u*u);Q=(-g-W*h-3.*P*v*u)/(u*u*u);
 auto f0=b0[0],j0=b0[2];
 I r02=r0*r0;
 I d0=j0[1]+c0[2][0]+r02*r02*r02*r02*r02*r02*r02*r02*r02*r02*r02*r02*r02*r02+pm(up(.0001)),e0=2.*j0[2]+c0[2][1]-28.*r02*r02*r02*r02*r02*r02*r02*r02*r02*r02*r02*r02*r02*r0+pm(up(.0001));
 I u0=f0[1],v0=f0[2]*2.;
 I W0=-d0/u0,P0=(-e0-W0*v0)/(u0*u0);
 P=meet(P,P0+Q*u*range);
 W=meet(W,W0+P*u*range);
 return true;
}

extern "C" int fflush(void *);
int leaves;
void prove(double a,double b,int part){
 I F,W,P,Q;
 if(b-a<=1./32&&compute(I(a,b),F,W,P,Q)){
    bool ok=F.a>up(.0125)&&(W*F).b<48.;
    if(a< -24./32)ok=ok&&P.b<0;
    if(a>=-24./32&&a< -22./32)ok=ok&&Q.b<0&&W.a>0;
    if(a>=-22./32)ok=ok&&P.a>0;
    if(part==1){
      bool slope=P.b<0.||((F*W).a>21.&&(F*P-W*dn(.67)).b<0);
      ok=ok&&slope;
    }
    if(part==2)ok=ok&&(Q*F*F+W*up(.04)).b<0&&W.a>0;
    if(part==3){
      bool slope=(P*F-W*up(.910)).a>0.;
      double cut[]={18.};
      double bound[]={.860};
      for(int i=0;i<1;i++){
        if((F*W).b<dn(cut[i])&&(F*P-W*up(bound[i])).a>0)slope=true;
      }
      ok=ok&&slope;
    }
    if(ok){leaves++;return;}
 }
 if(b-a<1./32768){printf("bad r=[%.12g,%.12g] F %.8g W %.8g W' %.8g W'' %.8g FW %.8g ratio %.8g\n",a,b,F.a,W.a,P.b,Q.b,(F*W).a,F.b*P.b/W.a);exit(2);}
 double m=(a+b)/2;prove(a,m,part);prove(m,b,part);
}
int main(){
 const double r[4]={-1.,-21./32,-1./2,143./128};
 I F,W,P,Q;
 for(int i=0;i<=3;i+=3){
   require(compute(r[i],F,W,P,Q)&&W.b<0,100+i);
   printf("r=%.8g W in [%.8g,%.8g]\n",r[i],W.a,W.b);
 }
 for(int i=0;i<3;i++){
   steps=leaves=0;
   double width[] = {1./64,1./512,1./128};
   for(double x=r[i];x<r[i+1];x+=width[i])prove(x,mn(x+width[i],r[i+1]),i+1);
   printf("window %d proved: %d boxes, %d steps including rejected boxes\n",i+1,leaves,steps);fflush(nullptr);
 }
}

