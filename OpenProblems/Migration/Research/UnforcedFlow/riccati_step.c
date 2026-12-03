/* A proposal for the periodic Riccati witness. Its output must be checked. */
#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif
static void rhs(double c,double b,double a,double g,double h,double *z) {
    z[0]=g-b*b; z[1]=c-b*a; z[2]=h+2*b-a*a;
}
EXPORT int proposal(int n,double ds,const double *g,const double *h,double *state,double *out) {
    double c=state[0],b=state[1],a=state[2];
    for(int j=n-1;j>=0;--j) {
        int i=(j+1)%n,jg=2*i,mid=(jg+2*n-1)%(2*n),next=2*j;
        out[i]=c; out[n+i]=b; out[2*n+i]=a;
        double x[3],y[3],z[3],w[3];
        rhs(c,b,a,g[jg],h[jg],x);
        rhs(c+ds*x[0]/2,b+ds*x[1]/2,a+ds*x[2]/2,g[mid],h[mid],y);
        rhs(c+ds*y[0]/2,b+ds*y[1]/2,a+ds*y[2]/2,g[mid],h[mid],z);
        rhs(c+ds*z[0],b+ds*z[1],a+ds*z[2],g[next],h[next],w);
        c+=ds*(x[0]+2*y[0]+2*z[0]+w[0])/6;
        b+=ds*(x[1]+2*y[1]+2*z[1]+w[1])/6;
        a+=ds*(x[2]+2*y[2]+2*z[2]+w[2])/6;
        if(!(c<100&&c>-100&&b<100&&b>-100&&a<100&&a>-100))return 0;
    }
    state[0]=c;state[1]=b;state[2]=a;return 1;
}

