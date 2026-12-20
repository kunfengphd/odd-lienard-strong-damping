// Audit enclosures by exact signed-integer arithmetic on the binary64 words.
// Requires finite inputs, the IEEE encoding and unsigned 128-bit products.
using U128=unsigned __int128;
static UInt adds,prods,divs,squares,roots,vnodes,bnodes,lnodes;
static inline UInt bits(double x){return __builtin_bit_cast(UInt,x);}
static inline UInt man(UInt x){return (x&((1ULL<<52)-1))|((x>>52)?(1ULL<<52):0);}
static inline int ex(UInt x){int k=int(x>>52);return k?k:1;}
static inline UInt mag(double x){UInt u=bits(x)&0x7fffffffffffffffULL;if((u>>52)==2047)exit(31);return u;}
// Compare a+b:c, nonnegative IEEE words.
static int addpos(UInt a,UInt b,UInt c){
 if(a<b){UInt t=a;a=b;b=t;}
 if(a>=c)return a>c||b?1:0;
 if(!b)return -1;
 int ea=ex(a),ec=ex(c),eb=ex(b);
 if(ec-ea>=2)return -1;
 UInt d=(man(c)<<(ec-ea))-man(a);
 if(ea-eb>=53)return -1;
 U128 r=U128(d)<<(ea-eb);
 return man(b)>r?1:man(b)<r?-1:0;
}
// Sign of a+b-c
static int acmp(double a,double b,double c){
 UInt x=mag(a),y=mag(b),z=mag(c);
 if(a>=0){
  if(b>=0)return c<0?1:addpos(x,y,z);
  return c<0?addpos(x,z,y):-addpos(y,z,x);
 }else{
  if(b>=0)return c<0?addpos(y,z,x):-addpos(x,z,y);
  return c>0?-1:-addpos(x,y,z);
 }
}
// Sign of a*b-c; compare integer mantissas on a common scale.
static int pcmp(double a,double b,double c){
 UInt x=mag(a),y=mag(b),z=mag(c);
 if(!x||!y)return (c<0)-(c>0);
 int s=((a<0)==(b<0))?1:-1;
 if(!z||((c>0)!=(s>0)))return s;
 int shift=ex(x)+ex(y)-ex(z)-1075;
 if(shift>=53)return s;
 if(shift<=-106)return -s;
 U128 p=U128(man(x))*man(y),q=man(z);
 if(shift>0){if(p>q)return s;p<<=shift;}
 else if(shift<0){if(q>p)return -s;if(q>((((U128)1<<106)-1)>>(-shift)))return -s;q<<=-shift;}
 return s*((p>q)-(p<q));
}
static void checkAdd(Iv a,Iv b,Iv r){
 ++adds;
 if(acmp(a.l,b.l,r.l)<0||acmp(a.h,b.h,r.h)>0)exit(32);
}
static void checkMul(Iv a,Iv b,Iv r){
 ++prods;
 if(a.l>=0 && b.l>=0){
  if(pcmp(a.l,b.l,r.l)<0||pcmp(a.h,b.h,r.h)>0)exit(33);
 }else{
  double x[2]={a.l,a.h},y[2]={b.l,b.h};
  for(double i:x)for(double j:y)if(pcmp(i,j,r.l)<0||pcmp(i,j,r.h)>0)exit(34);
 }
}
static void checkDiv(Iv a,Iv b,Iv r){
 ++divs;
 if(!(b.l>0)||pcmp(r.l,r.l>=0?b.h:b.l,a.l)>0||pcmp(r.h,r.h>=0?b.l:b.h,a.h)<0)exit(35);
}
static void checkSqr(Iv x,Iv r){
 ++squares;
 if(pcmp(x.l,x.l,r.l)<0||pcmp(x.h,x.h,r.l)<0||pcmp(x.l,x.l,r.h)>0||pcmp(x.h,x.h,r.h)>0)exit(36);
 if(x.l<=0&&x.h>=0&&r.l>0)exit(37);
}
static void checkRoot(Iv x,Iv r){
 ++roots;
 if(r.l<0||pcmp(r.l,r.l,x.l)>0||pcmp(r.h,r.h,x.h)<0||r.h<r.l)exit(38);
}

