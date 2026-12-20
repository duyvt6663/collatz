// Independent evaluation of the W616 transfer operator at width 20 (double precision).
// Written from the definitions in W616 section 1; shares no code with the published replay.
//   A_{n,j}(x) = p^j (1-p)^(n-j) * sum over words of length n with j odd steps of e(x F)
//   prepend one decision: F -> 2F (even) or 2F + 3^j (odd, j = old count)
//   a_{n+1,j}[l] = (1-p) a_{n,j}[l mod 2^n] + p e(3^(j-1) (l+t)/2^(n+1)) a_{n,j-1}[l mod 2^n]
// usage: tp potential_new.txt first last out.tsv        (intervals first..last-1, t=u/Q)
//        tp potential_new.txt probe u l1 l2 ...          (print a_{20,j}[l] at t=u/Q)
#include <complex.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define M 20
#define NN (1L<<M)
#define Q 8192L
#define CELLS 256L
typedef unsigned __int128 u128;
static double Pot[128];
static const double p = 0.63;
static double potcell(long k){ k%=CELLS; if(k<0)k+=CELLS; long i = k<128? k : 255-k; return Pot[i]; }
static unsigned long pow3[M+2];
static double complex *buf; // (M+1) rows of NN
static void evaluate(long u){
    // t = u/Q
    buf[0]=1.0;
    for(int n=0;n<M;n++){
        long h=1L<<n;            // old length 2^n labels
        unsigned long mod=(unsigned long)Q*2UL*(unsigned long)h; // denominator of phase: Q*2^(n+1)
        for(int j=n+1;j>=0;j--){
            double complex *row=buf+(long)j*NN;
            if(j==0){
                for(long l=0;l<h;l++){ double complex a=(1-p)*row[l]; row[l]=a; row[l+h]=a; }
                continue;
            }
            double complex *below=buf+(long)(j-1)*NN;
            unsigned long m3=pow3[j-1];
            for(long l=0;l<h;l++){
                u128 num=(u128)m3*(u128)((unsigned long)l*(unsigned long)Q+(unsigned long)u);
                unsigned long red=(unsigned long)(num%mod);
                double ang=2.0*M_PI*((double)red/(double)mod);
                double complex ph=cos(ang)+I*sin(ang);
                double complex a=(j==n+1)?0.0:(1-p)*row[l];
                double complex b=p*ph*below[l];
                row[l]=a+b; row[l+h]=a-b;
            }
        }
    }
}
int main(int argc,char**argv){
    if(argc<4){fprintf(stderr,"usage\n");return 2;}
    FILE*f=fopen(argv[1],"r"); if(!f){perror("potential");return 2;}
    for(int i=0;i<128;i++){ long v; if(fscanf(f,"%ld",&v)!=1){fprintf(stderr,"bad potential\n");return 2;} Pot[i]=v/1e7; }
    fclose(f);
    pow3[0]=1; for(int j=1;j<=M+1;j++)pow3[j]=3*pow3[j-1];
    buf=malloc(sizeof(double complex)*(M+1)*NN); if(!buf){fprintf(stderr,"oom\n");return 2;}
    if(strcmp(argv[2],"probe")==0){
        long u=atol(argv[3]); evaluate(u);
        for(int i=4;i<argc;i++){ long l=atol(argv[i]);
            for(int j=0;j<=M;j++){ double complex z=buf[(long)j*NN+l]; printf("%ld %ld %d %.17g %.17g\n",u,l,j,creal(z),cimag(z)); } }
        return 0;
    }
    long first=atol(argv[2]),last=atol(argv[3]);
    FILE*out=fopen(argv[4],"w"); if(!out){perror("out");return 2;}
    double *prev=malloc(sizeof(double)*(M+1)*NN),*cur=malloc(sizeof(double)*(M+1)*NN);
    double *sl=malloc(sizeof(double)*NN),*sr=malloc(sizeof(double)*NN),*sp=malloc(sizeof(double)*NN);
    const double r=47.0/16.0;
    const u128 D=(u128)NN*(u128)Q/(u128)CELLS; // cells of width 1/256 in units of 1/(N Q)
    evaluate(first);
    for(long i=0;i<(M+1)*NN;i++)prev[i]=cabs(buf[i]);
    for(long u=first;u<last;u++){
        evaluate(u+1);
        for(long i=0;i<(M+1)*NN;i++)cur[i]=cabs(buf[i]);
        memset(sl,0,sizeof(double)*NN);memset(sr,0,sizeof(double)*NN);memset(sp,0,sizeof(double)*NN);
        for(int j=0;j<=M;j++){
            for(long l=0;l<NN;l++){
                u128 lo=(u128)pow3[j]*(u128)((unsigned long)l*(unsigned long)Q+(unsigned long)u);
                u128 hi=lo+(u128)pow3[j];            // image of right endpoint u+1
                u128 k0=lo/D,k1=hi/D;
                // interval weight: largest potential over every cell touched, floors of both ends included
                double w=0; for(u128 k=k0;k<=k1;k++){ double v=potcell((long)(k%CELLS)); if(v>w)w=v; }
                // pointwise potential at the left endpoint (smaller neighbour on a cell boundary)
                double pw=potcell((long)(k0%CELLS));
                if(lo%D==0){ double v=potcell((long)((k0+CELLS-1)%CELLS)); if(v<pw)pw=v; }
                long s=(long)j*NN+l;
                sl[l]+=prev[s]*w; sr[l]+=cur[s]*w; sp[l]+=prev[s]*pw;
            }
        }
        double L=0,R=0,Pw=0;
        for(long l=0;l<NN;l++){ L+=pow(sl[l],r); R+=pow(sr[l],r); Pw+=pow(sp[l],r); }
        L=pow(L,1/r); R=pow(R,1/r); Pw=pow(Pw,1/r);
        // source potential of the interval and pointwise at the grid point u
        double pc=potcell(u*CELLS/Q);
        double pp=pc; if(u%(Q/CELLS)==0 && u>0){ double v=potcell(u*CELLS/Q-1); if(v<pp)pp=v; }
        fprintf(out,"%ld\t%.15g\t%.15g\t%.15g\t%.15g\t%.15g\n",u,L,R,pc,Pw,pp);
        fflush(out);
        double *tmp=prev;prev=cur;cur=tmp;
    }
    fclose(out);
    return 0;
}
