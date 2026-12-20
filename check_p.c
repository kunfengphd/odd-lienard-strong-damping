/* Forward enclosures of the universal descending branch. Binary64,
   IEEE round-to-nearest. Compile without fast-math or contractions. */
extern int printf(const char *,...);
extern void exit(int);
extern int atoi(const char*);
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
static void series(Arr *d,B x,State A,int order,int two){
    d->y[0]=A.y;d->a[0]=recip(A.y);d->u[0]=A.u;
    d->p[0]=A.p;d->j[0]=A.j;
    for(int k=0;k<order;k++){
        if(k)d->a[k]=neg(mul(d->a[0],conv(d->y+1,d->a,k-1)));
        B slope=k==0?sq(x):k==1?s(2,x):k==2?n(1):n(0);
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
        d->v[k+1]=divi(s(2,add(mul(x,d->pv[k]),k?d->pv[k-1]:n(0))),k+1);
        d->t[k+1]=divi(s(2,add(mul(x,d->tu[k]),k?d->tu[k-1]:n(0))),k+1);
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
    B bound=s(dx,sub(recip(M.y),sq(step)));
    if(!(bound.l>-d&&bound.h<d))return 0;
    M.u.l=lo(0,dn(A->u.l));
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
    double x=-64;
    B base=add(z,divi(n(262144.),3));
    /* The incoming tail integral differs from 3/(2*64^2) by < 7e-9. */
    State a={add(base,b(3./8192-7e-9,3./8192)),b(1-2e-9,1),
             b(0,3e-14),b(0,2e-19),bb(4e-11),bb(2e-15)};
    while(x<4){
        if(x==0)leftP=a.p.h;
        if(x>=2 && a.y.l>=.5/(x*x)+1e-10&&a.y.h<=2/(x*x)-1e-10&&a.u.h<1e-12){
            if(!(a.p.h<10&&a.j.h<50))exit(8);
            a.p=add(a.p,b(0,1e-9));a.v=add(a.v,bb(1e-8));a.t=add(a.t,bb(1e-7));
            return a;
        }
        double dx=1;
        double cap=0.067*a.y.l/(1/a.y.l+x*x+.01);
        while(dx>cap || x+dx>4 || (x<0 && x+dx>0)){dx*=.5;if(dx<0x1p-25)exit(3);}
        while(dx>=0x1p-25&&!one(x,dx,&a))dx*=.5;
        if(!(dx>=0x1p-25)){printf("step fail %g\n",x);exit(3);}
        x+=dx;steps++;
    }
    printf("tail fail z %g x %g y %g %g u %g\n",z.l,x,a.y.l,a.y.h,a.u.h);exit(4);return a;
}
static double minp=100,minv=100,mint=100,minw=100;
static int count;
static void test(double l,double h,int k){
    State a=solve(b(l,h));
    B rem=sub(a.p,mul(b(l,h),a.v));
    if(!(a.p.l>2.04 && a.v.l>.38 && rem.l>1.7 && a.t.l>-.12)){
        if(k>=16){printf("FAILED at %.10g, p %g v %g rem %g t %g\n",l,a.p.l,a.v.l,rem.l,a.t.l);exit(2);}
        double m=(l+h)*.5;test(l,m,k+1);test(m,h,k+1);return;
    }
    count++;
    minp=lo(minp,a.p.l);minv=lo(minv,a.v.l);mint=lo(mint,a.t.l);minw=lo(minw,rem.l);
}
int main(int argc,char**argv){
    if(argc>1){
       for(int i=0;i<=12;i++){double z=i*.25;steps=0;
           State a=solve(b(z,z+1./(1<<atoi(argv[1]))));
           printf("z %.2f P %.6f %.6f v %.6f %.6f t %.6f %.6f  %d\n",z,a.p.l,a.p.h,a.v.l,a.v.h,a.t.l,a.t.h,steps);}
       return 0;
    }
    State a=solve(n(3));
    if(!(dn(a.p.l-leftP)>4.4))return 5;
    printf("p(3) >= %.8f, left contribution <= %.8f\n",a.p.l,leftP);
    for(int i=0;i<384;i++)test(i/128.,(i+1)/128.,7);
    printf("%d intervals, %d steps, p %.8f, p' %.8f, p-zp' %.8f, p'' %.8f\n",count,steps,minp,minv,minw,mint);
    return 0;
}
