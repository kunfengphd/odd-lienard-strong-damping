/* Forward enclosures of the universal descending branch. Binary64,
   IEEE round-to-nearest. Compile without fast-math or contractions. */
extern int printf(const char *,...);
extern void exit(int);
#define N 8
typedef struct {double l,h;} B;
static inline double lo(double a,double b){return a<b?a:b;}
static inline double hi(double a,double b){return a>b?a:b;}
static inline double absf(double x){return x<0?-x:x;}
static inline double up(double x){return x+(absf(x)*0x1p-51+0x1p-960);}
static inline double dn(double x){return x-(absf(x)*0x1p-51+0x1p-960);}
static inline B b(double a,double c){if(!(a>=-1e140 && c<=1e140 && a<=c))exit(10);return (B){a,c};}
static inline B n(double x){return b(x,x);}
static inline B add(B x,B y){return b(dn(x.l+y.l),up(x.h+y.h));}
static inline B neg(B x){return b(-x.h,-x.l);}
static inline B sub(B x,B y){return add(x,neg(y));}
static inline B mul(B x,B y){
    double a=x.l*y.l,c=x.l*y.h,d=x.h*y.l,e=x.h*y.h;
    return b(dn(lo(lo(a,c),lo(d,e))),up(hi(hi(a,c),hi(d,e))));
}
static inline B s(double c,B x){return c>=0?b(dn(c*x.l),up(c*x.h)):neg(s(-c,x));}
static inline B divi(B x,double a){return b(dn(x.l/a),up(x.h/a));}
static inline B recip(B x){return b(dn(1/x.h),up(1/x.l));}
static inline B sq(B x){return mul(x,x);}
static inline B bb(double a){return b(-a,a);}
static inline B conv(B *x,B *y,int k){
    B v=n(0);for(int i=0;i<=k;i++)v=add(v,mul(x[i],y[k-i]));return v;
}
typedef struct { B y,u,p,j,v,t; } State;
/* a=1/Y, f=u/Y^2, p=2 integral u/Y^3, j=integral f^2.
   v and t are the integrations by parts for the derivatives of p. */
typedef struct {B y[N+1],a[N+1],u[N+1],a2[N+1],f[N+1],p[N+1],j[N+1],
                pv[N+1],q[N+1],tu[N+1],v[N+1],t[N+1];} Arr;
static inline B thirteenth(B*x,B*y,int k){
    B v=n(0);for(int i=0;i<=k && i<=13;i++)v=add(v,mul(x[i],y[k-i]));return v;
}
static void series(Arr *d,B x,State A,int order,int two){
    d->y[0]=A.y;d->a[0]=recip(A.y);d->u[0]=A.u;
    d->p[0]=A.p;d->j[0]=A.j;
    B x2=sq(x),x3=mul(x2,x),x4=sq(x2),x5=mul(x4,x),x6=mul(x4,x2);
    B x7=mul(x4,x3),x8=sq(x4);
    B x9=mul(x8,x),x10=mul(x8,x2);
    B x11=mul(x10,x),x12=mul(x10,x2);
    B x13=mul(x12,x),x14=mul(x12,x2);
    B cube[]={x13,s(13,x12),s(78,x11),s(286,x10),s(715,x9),s(1287,x8),s(1716,x7),s(1716,x6),s(1287,x5),s(715,x4),s(286,x3),s(78,x2),s(13,x),n(1)};
    B coef[]={x14,s(14,x13),s(91,x12),s(364,x11),s(1001,x10),s(2002,x9),s(3003,x8),s(3432,x7),s(3003,x6),s(2002,x5),s(1001,x4),s(364,x3),s(91,x2),s(14,x),n(1)};
    for(int k=0;k<order;k++){
        if(k)d->a[k]=neg(mul(d->a[0],conv(d->y+1,d->a,k-1)));
        B slope=k<=14?coef[k]:n(0);
        d->y[k+1]=divi(sub(d->a[k],slope),k+1);
        d->a2[k]=conv(d->a,d->a,k);
        d->f[k]=conv(d->u,d->a2,k);
        d->u[k+1]=divi(neg(d->f[k]),k+1);
        if(two)continue;
        d->p[k+1]=divi(s(2,conv(d->f,d->a,k)),k+1);
        d->j[k+1]=divi(conv(d->f,d->f,k),k+1);
        d->pv[k]=conv(d->u,d->p,k);
        d->q[k]=sub(s(1.5,conv(d->p,d->p,k)),s(6,d->j[k]));
        d->tu[k]=conv(d->u,d->q,k);
        d->v[k+1]=divi(s(14,thirteenth(cube,d->pv,k)),k+1);
        d->t[k+1]=divi(s(14,thirteenth(cube,d->tu,k)),k+1);
    }
}
static inline B incr(B *X,B *E,double h){
    B v=E[N];for(int k=N-1;k>=1;k--)v=add(X[k],s(h,v));return s(h,v);
}
static int one(double x,double dx,State *A){
    B step=b(x,x+dx);
    double d=A->y.l*.15;
    State M=*A;
    M.y=add(M.y,bb(d));
    B bound=s(dx,sub(recip(M.y),mul(mul(sq(sq(sq(step))),sq(sq(step))),sq(step))));
    if(!(bound.l>-d&&bound.h<d))return 0;
    M.u.l=hi(0,sub(A->u,s(dx,mul(A->u,sq(recip(M.y))))).l);
    B h=b(0,dx), f=mul(M.u,sq(recip(M.y)));
    M.p=add(M.p,mul(h,s(2,mul(f,recip(M.y)))));
    M.j=add(M.j,mul(h,sq(f)));
    Arr E,U,L,T;
    series(&E,step,M,N,0);
    State au=*A,al=*A;
    au.y=n(A->y.h);au.u=n(A->u.h);al.y=n(A->y.l);al.u=n(A->u.l);
    series(&U,n(x),au,N-1,1);series(&L,n(x),al,N-1,1);
    series(&T,n(x),*A,N-1,0);
    B y=b(add(al.y,incr(L.y,E.y,dx)).l,add(au.y,incr(U.y,E.y,dx)).h);
    B u=b(add(al.u,incr(L.u,E.u,dx)).l,add(au.u,incr(U.u,E.u,dx)).h);
    u.l=hi(0,u.l);u.h=lo(u.h,A->u.h);
    if(!(y.l>0&&y.l<=y.h&&u.l<=u.h))return 0;
    A->y=y;A->u=u;
    A->p=add(A->p,incr(T.p,E.p,dx));A->j=add(A->j,incr(T.j,E.j,dx));
    A->v=add(A->v,incr(T.v,E.v,dx));A->t=add(A->t,incr(T.t,E.t,dx));
    return 1;
}
static int steps;
static double leftP;
static State solve(B z){
    double x=-3;
    B base=add(z,divi(n(14348907.),15));
    State a={add(base,b(15./66961566-1e-9,15./66961566+1e-15)),b(1-4e-10,1),
             b(0,2e-14),b(0,3e-19),bb(5e-10),bb(3e-14)};
    while(x<2){
        if(x==0)leftP=a.p.h;
        if(x>=1.25 && a.y.l>=.5/(x*x*x*x*x*x*x*x*x*x*x*x*x*x)+1e-10&&a.y.h<=2/(x*x*x*x*x*x*x*x*x*x*x*x*x*x)-1e-10&&a.u.h<1e-16){
            if(!(a.p.h<60&&a.j.h<500))exit(8);
            a.p=add(a.p,b(0,1e-9));a.v=add(a.v,bb(1e-8));a.t=add(a.t,bb(1e-7));
            return a;
        }
        double dx=.0625;
        double cap=0.080*a.y.l/(1/a.y.l+x*x*x*x*x*x*x*x*x*x*x*x*x*x+.01);
        while(dx>cap || x+dx>2 || (x<0 && x+dx>0)){dx*=.5;if(dx<0x1p-25)exit(3);}
        while(dx>=0x1p-25&&!one(x,dx,&a))dx*=.5;
        if(!(dx>=0x1p-25)){printf("step fail %g\n",x);exit(3);}
        x+=dx;steps++;
    }
    printf("tail fail z %g x %g y %g %g u %g\n",z.l,x,a.y.l,a.y.h,a.u.h);exit(4);return a;
}
static int count;
static void test(double l,double h,int k){
    State a=solve(b(l,h));
    B z=b(l,h),V=mul(z,a.p);
    const int lim[]={1800};
    const int ratio[]={860};
    B w=s(1000,mul(z,a.v));
    int ok=w.h<s(910,a.p).l && (s(100,V).h<=2100 || w.l>s(670,a.p).h);
    for(int i=0;i<1;i++)
      if(!(s(100,V).l>lim[i] || w.h<s(ratio[i],a.p).l))ok=0;
    B sign=add(s(100,mul(sq(z),a.t)),s(4,a.p));
    if(!(ok && a.p.l>0 && a.v.l>0 && sign.l>0)){
        if(k>=19){printf("Failure z=%.10g, p %g, v %g, t %g\n",l,a.p.l,a.v.l,a.t.l);exit(2);}
        double mid=(l+h)*.5;test(l,mid,k+1);test(mid,h,k+1);return;
    }
    count++;
}
int main(void){
    State a=solve(n(2));
    B value=s(2,a.p);
    if(!(s(100,value).l>4800))return 5;
    printf("m=14, V(2) >= %.8f\n",value.l);
    for(int i=255;i>=0;i--)test(i/128.,(i+1)/128.,7);
    printf("%d intervals, %d steps, all strict tests passed\n",count,steps);
    return 0;
}
