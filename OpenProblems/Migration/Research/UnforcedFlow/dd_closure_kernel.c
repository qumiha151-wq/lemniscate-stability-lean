/* Radix two high/low arithmetic for finite Fourier-polynomial certificates.
   Compile without fast math or contraction. Each exported transform is unnormalized. */
#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif
typedef struct { double h,l; } dd;
typedef struct { dd r,i; } zz;
static dd two(double a,double b) {
    double s=a+b, bb=s-a, e=(a-(s-bb))+(b-bb); dd z={s,e}; return z;
}
static dd add(dd a,dd b) {
    dd p=two(a.h,b.h); double e=(a.l+b.l)+p.l; return two(p.h,e);
}
static dd neg(dd a) {dd z={-a.h,-a.l};return z;}
static dd sub(dd a,dd b) {return add(a,neg(b));}
static double prod_err(double a,double b,double p) {
    double ca=134217729.0*a,cb=134217729.0*b;
    double ah=ca-(ca-a),al=a-ah,bh=cb-(cb-b),bl=b-bh;
    return ((ah*bh-p)+ah*bl+al*bh)+al*bl;
}
static dd mul(dd a,dd b) {
    double p=a.h*b.h,e=prod_err(a.h,b.h,p);
    return two(p,e+(a.h*b.l+a.l*b.h));
}
static dd scale(dd a,double c) {dd b={c,0};return mul(a,b);}
static dd val(double x){dd t={x,0};return t;}
static zz zadd(zz a,zz b){zz z={add(a.r,b.r),add(a.i,b.i)};return z;}
static zz zsub(zz a,zz b){zz z={sub(a.r,b.r),sub(a.i,b.i)};return z;}
static zz zmul(zz a,zz b){zz z={sub(mul(a.r,b.r),mul(a.i,b.i)),add(mul(a.r,b.i),mul(a.i,b.r))};return z;}
static zz zreal(zz a,dd b){zz z={mul(a.r,b),mul(a.i,b)};return z;}
static zz zmul_i(zz a){zz z={neg(a.i),a.r};return z;}
static zz zconj(zz a){zz z={a.r,neg(a.i)};return z;}
static void transform(int n,zz *a,const zz *roots,int sign) {
    for(int i=1,j=0;i<n;i++) {
        int bit=n>>1;for(;j&bit;bit>>=1)j^=bit;j^=bit;
        if(i<j){zz v=a[i];a[i]=a[j];a[j]=v;}
    }
    for(int m=1;m<n;m<<=1){
        int step=n/(2*m);
        for(int i=0;i<n;i+=2*m)for(int j=0;j<m;j++) {
            zz w=roots[j*step];if(sign<0)w.i=neg(w.i);
            zz u=a[i+j],v=zmul(a[i+j+m],w);a[i+j]=zadd(u,v);a[i+j+m]=zsub(u,v);
        }
    }
}
EXPORT void dd_fft(int n,zz *a,const zz *roots,int sign){transform(n,a,roots,sign);}
static void trig(dd x,const dd *coef,const dd *halfpi,dd *cosine,dd *sine){
    double approx=x.h/halfpi->h;int j=(int)(approx+(approx>=0?.5:-.5));
    dd t=sub(x,scale(*halfpi,j)),u=mul(t,t),c=val(0),s=val(0);
    for(int k=15;k>=0;k--){c=add(coef[2*k],mul(u,c));s=add(coef[2*k+1],mul(u,s));}
    s=mul(t,s);
    switch((j%4+4)%4){
        case 0:*cosine=c;*sine=s;break;
        case 1:*cosine=neg(s);*sine=c;break;
        case 2:*cosine=neg(c);*sine=neg(s);break;
        default:*cosine=s;*sine=neg(c);break;
    }
}
EXPORT int dd_mean_tangent(int n,zz *a,const zz *roots,const dd *coef,const dd *halfpi,dd *out) {
    transform(n,a,roots,1);dd re=val(0),im=val(0);
    for(int i=0;i<n;i++){
        if(!(a[i].r.h<1000 && a[i].r.h>-1000))return 0;
        dd x,y;trig(a[i].r,coef,halfpi,&x,&y);re=add(re,x);im=add(im,y);
    }
    out[0]=scale(re,1.0/n);out[1]=scale(im,1.0/n);return 1;
}

