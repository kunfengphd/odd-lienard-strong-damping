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
// A: flow in v up to 8. x[v], J[v] where J = integral y^2/A dy.
struct Pos{
 static const int D=3,n=2;
 static bool series(I t,I,S<3> w,J<3> a[3][N+1]){
  J<3> p[N],b[N],q[N];auto x=a[0];
  x[0]=w[0];a[1][0]=w[1];
  for(int i=0;i<N;i++){
    p[i]=conv(x,x,i);
    b[i]=p[i]*t;if(i)b[i]=b[i]+p[i-1];else b[i][0]=b[i][0]+1.;
    if(!i&&b[0][0].a<=0)return false;
    q[i]=iconv(b,q,i);
    x[i+1]=(q[i]*t+(i?q[i-1]:J<3>()))*rec(i+1.);
    a[1][i+1]=conv(p,q,i)*rec(i+1.);
  }return true;
 }
 static void lead(I v,I,S<3> w,double h,S<3>& z){
  auto x=w[0];I H=1.+v*x[0]*x[0],F=v/H,L=1.-2.*x[0]*F*F*h;
  if(L.a<=0)return;
  auto val=[&](I y){return y+v*h/(1.+v*y*y);};
  z[0][0]=I(val(x[0].a).a,val(x[0].b).b);
  I b=-F*F+4.*x[0]*x[0]*F*F*F;
  I c=4.*x[0]*F*F*F-8.*x[0]*x[0]*x[0]*F*F*F*F;
  z[0][1]=x[1]*L;
  z[0][2]=x[2]*L+h*b*x[1]*x[1];
  z[0][3]=x[3]*L+h*(2.*b*x[1]*x[2]+c*x[1]*x[1]*x[1]);
 }
};
// A tail. Independent t=1/2-v^(-1/3), unknowns D,G,J-log(v).
struct Far{
 static const int D=3,n=3;
 static bool series(I t,I,S<3>w,J<3>a[3][N+1]){
  J<3> b[N],q[N],l[N];I z[6][6];
  z[0][0]=1;
  for(int i=1;i<=5;i++)for(int k=0;k<=i;k++)
   z[i][k]=z[i-1][k]*(.5-t)-(k?z[i-1][k-1]:I());
  for(int j=0;j<3;j++)a[j][0]=w[j];
  for(int i=0;i<N;i++){
   b[i]=conv(a[1],a[1],i);if(i<=5)b[i][0]=b[i][0]+z[5][i];
   if(!i&&b[0][0].a<=0)return false;
   q[i]=iconv(b,q,i);
   J<3> f,g,l0;
   for(int k=0;k<=i&&k<=4;k++){
    if(k<=1)f=f+q[i-k]*z[1][k];
    g=g+q[i-k]*z[4][k];
    l0=l0-a[1][i-k]*z[4][k];
    if(k<=2)l0=l0+a[0][i-k]*(z[2][k]*3.);
   }l[i]=l0;
   a[0][i+1]=f*(I(3.)/I(i+1.));
   a[1][i+1]=conv(l,q,i)*rec(i+1.);
   a[2][i+1]=g*(I(-3.)/I(i+1.));
  }return true;
 }
 static void lead(I,I,S<3>,double,S<3>&){}
};
// B in t=y-r. E=exp(-J), G'=-2y E/B. Jets in -r.
struct Neg{
 static const int D=2,n=3;
 static bool series(I t,I r,S<2>w,J<2>a[3][N+1]){
  J<2> q[N],p[N],g[N],s;
  s[0]=r+t;s[1]=-1.;auto ss=s*s;
  for(int j=0;j<3;j++)a[j][0]=w[j];
  if(w[0][0].a<=0)return false;
  for(int i=0;i<N;i++){
   q[i]=iconv(a[0],q,i);
   p[i]=conv(a[1],q,i);
   g[i]=(s*p[i]+(i?p[i-1]:J<2>()))*(-1.);
   auto j=q[i];if(i==0)j=j-ss;if(i==1)j=j-s*2.;if(i==2)j[0]=j[0]-1.;
   a[0][i+1]=j*rec(i+1.);
   a[1][i+1]=(s*g[i]+(i?g[i-1]:J<2>()))*rec(i+1.);
   a[2][i+1]=g[i]*(I(2.)/I(i+1.));
  }return true;
 }
 static void lead(I t,I r,S<2>w,double h,S<2>&z){
  auto x=w[0],e=w[1];I y=r+t,q=y*y,f=rec(x[0]),l=1.-f*f*h;
  if(l.a<0)return;
  auto fn=[&](I u){return u+h*(rec(u)-q);};
  z[0][0]=I(fn(x[0].a).a,fn(x[0].b).b);
  z[0][1]=x[1]*l+2.*y*h;
  z[0][2]=x[2]*l+h*(f*f*f*x[1]*x[1]-1.);
  I k=1.-q*f*h,m=(2.*y*f+q*x[1]*f*f)*h;
  z[1][0]=k*e[0];
  z[1][1]=k*e[1]+m*e[0];
  z[1][2]=k*e[2]+m*e[1]-h*e[0]*(f+2.*y*x[1]*f*f+q*f*f*(x[1]*x[1]*f-x[2]));
 }
};
// Peak B at z=sqrt(2t)=1/16. Solve z a'=1/a-a-z y^2.
S<2> start(I r){
 constexpr int K=28;J<2> a[K+1],b[K+1],e[K+1],p[K+1],g[K+1],s;
 a[0][0]=e[0][0]=b[0][0]=1.;s[0]=r;s[1]=-1.;auto q=s*s;
 for(int i=0;i<K;i++){
  p[i]=conv(e,b,i);
  J<2> u;
  for(int j=1;j<=i;j++)u=u-a[j]*b[i+1-j];
  J<2> w=q*p[i],h=s*p[i]*2.,v;
  if(i==0)v=q;
  if(i>=2){w=w+s*p[i-2];h=h+p[i-2];if(i==2)v=s;}
  if(i>=4){w=w+p[i-4]*.25;if(i==4)v[0]=.25;}
  a[i+1]=(u-v)*rec(i+3.);
  b[i+1]=u-a[i+1];
  e[i+1]=w*(rec(i+1.)*(-1.));
  g[i+1]=h*(rec(i+1.)*(-1.));
 }
 S<2> out;for(int i=K;i>=0;i--){
  out[0]=out[0]*(1./16)+a[i];out[1]=out[1]*(1./16)+e[i];out[2]=out[2]*(1./16)+g[i];
 }
 for(int j=0;j<3;j++)for(int i=0;i<=2;i++)out[j][i]=out[j][i]+pm(1e-15);
 out[0]=out[0]*(1./16);return out;
}
int steps=0;
template<class Equ> bool advance(S<Equ::D>&w,I r,double from,double end,double bound){
 const int d=Equ::D,n=Equ::n;using Jet=J<d>;
 Jet a[3][N+1],b[3][N+1];
 double t=from,h=bound;
 while(t<end){
  h=mn(h,end-t);steps++;
  if(!Equ::series(t,r,w,a))return false;
  if constexpr(d==2){
    double v=w[0][0].a;
    while(h>.16*v*v)h*=.5;
  }
  for(;;){
   if(h<0x1p-24)return false;
   // Exact binary64 time sums, endpoint increments, and step squares.
   require(h<=.125&&h*0x1p26==int(h*0x1p26),4);
   S<d> z,box;
   for(int j=0;j<n;j++)z[j]=w[j]+a[j][1]*h;
   Equ::lead(t,r,w,h,z);
   I pw=1;for(int i=0;i<N;i++)pw=pw*h;
   // Last time coefficient over the whole segment, via a Taylor tube.
   bool ok=true;
   for(int j=0;j<n;j++)for(int k=0;k<=d;k++){
     I e;
     for(int i=N-1;i>=2;i--)e=a[j][i][k]+e*h;
     z[j][k]=z[j][k]+e*(h*h);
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
     if(!z[j][k].ok())ok=false;
    }
    if(ok){w=z;t+=h;if(h<bound)h*=2;break;}
   }
   h*=.5;
  }
 }
 return true;
}
bool compute(I r,I &F,I &W,I &P,I &Q){
 S<3> a;
 a[0][0]=r;a[0][1]=-1.;
 if(!advance<Pos>(a,r,0,8,.125))return false;
 S<3>b;
 b[0]=J<3>()-a[0]*a[0]*a[0]*rec(3.);b[0][0]=8.+b[0][0];
 b[1]=a[0]*.5;b[2]=a[1];
 if(!advance<Far>(b,r,0,.5,.03125))return false;
 auto f=b[0],j=b[2];F=f[0];
 auto c=start(r);
 double end=3;
 while(r.a+end<2.875)end+=.03125;
 while(r.a+end>2.90625)end-=.03125;
 if(!advance<Neg>(c,r,1./512,end,.0625))return false;
 I y=r+end;
 if(!(y.a>2.8&&y.b<3.1&&c[0][0].a>0.065&&c[0][0].b<.17&&c[0][1].mag()<1&&c[0][2].mag()<10))return false;
 for(int i=0;i<=2;i++)if(c[1][i].mag()>1e-11)return false;
 if(f[1].a<=0)return false;
 I d=j[1]+c[2][0]+r*r*r*r+pm(.0001),e=2.*j[2]+c[2][1]-4.*r*r*r+pm(.0001),g=6.*j[3]+2.*c[2][2]+12.*r*r+pm(.0001);
 I u=f[1],v=f[2]*2.,h=f[3]*6.;
 W=-d/u;P=(-e-W*v)/(u*u);Q=(-g-W*h-3.*P*v*u)/(u*u*u);
 return true;
}
int leaves;
void prove(double a,double b,int part){
 I F,W,P,Q;
 if(b-a<=1./256&&compute(I(a,b),F,W,P,Q)){
    bool ok=F.a>.375&&(W*F).b<9;
    if(part==1)ok=ok&&P.b<0.;
    if(part==2)ok=ok&&Q.b< -4.&&F.a>1.7&&W.a>0;
    if(part==3)ok=ok&&(P*F-W).a>0.;
    if(ok){leaves++;return;}
 }
 if(b-a<1./65536){printf("bad r=[%.12g,%.12g] F %.6g W %.6g W' %.6g W'' %.6g\n",a,b,F.a,W.a,P.a,Q.b);exit(2);}
 double m=(a+b)/2;prove(a,m,part);prove(m,b,part);
}
int main(){
 const double r[4]={-5./8,-1./8,5./16,21./16};
 I F,W,P,Q;
 for(int i=0;i<=3;i+=3){
   require(compute(r[i],F,W,P,Q)&&W.b<0,100+i);
   require(i==0?W.in(I(-.2769,-.2751)):W.in(I(-.2269,-.2261)),110+i);
   printf("r=%.8g W in [%.8g,%.8g]\n",r[i],W.a,W.b);
 }
 for(int i=0;i<3;i++){
   steps=leaves=0;
   prove(r[i],r[i+1],i+1);
   printf("window %d proved: %d boxes, %d steps including rejected boxes\n",i+1,leaves,steps);
 }
}
