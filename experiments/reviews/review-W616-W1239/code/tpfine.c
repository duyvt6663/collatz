// Pointwise evaluation of (T P)(t)/P(t) at t = u/QF for arbitrary fine denominators QF (double precision).
// Independent of the published replay. usage: tpfine potential QF first last step out.tsv
#include <complex.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define M 20
#define NN (1L<<M)
#define CELLS 256L
typedef unsigned __int128 u128;
static double Pot[128]; static const double p=0.63;
static double potcell(long k){ k%=CELLS; if(k<0)k+=CELLS; return Pot[k<128?k:255-k]; }
static unsigned long pow3[M+2]; static double complex *buf; static unsigned long QF;
static void evaluate(unsigned long u){
    buf[0]=1.0;
    for(int n=0;n<M;n++){
        long h=1L<<n; u128 mod=(u128)QF*2*(u128)h;
        for(int j=n+1;j>=0;j--){
            double complex *row=buf+(long)j*NN;
            if(j==0){ for(long l=0;l<h;l++){ double complex a=(1-p)*row[l]; row[l]=a; row[l+h]=a; } continue; }
            double complex *below=buf+(long)(j-1)*NN; unsigned long m3=pow3[j-1];
            for(long l=0;l<h;l++){
                u128 num=(u128)m3*((u128)l*(u128)QF+(u128)u);
                u128 red=num%mod;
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
    if(argc<7)return 2;
    FILE*f=fopen(argv[1],"r"); for(int i=0;i<128;i++){ long v; if(fscanf(f,"%ld",&v)!=1)return 2; Pot[i]=v/1e7; } fclose(f);
    QF=strtoul(argv[2],0,10); unsigned long first=strtoul(argv[3],0,10),last=strtoul(argv[4],0,10),step=strtoul(argv[5],0,10);
    pow3[0]=1; for(int j=1;j<=M+1;j++)pow3[j]=3*pow3[j-1];
    buf=malloc(sizeof(double complex)*(M+1)*NN); double *s=malloc(sizeof(double)*NN);
    FILE*out=fopen(argv[6],"w"); const double r=47.0/16.0;
    u128 D=(u128)NN*(u128)QF/(u128)CELLS; // requires 256 | N*QF
    for(unsigned long u=first;u<last;u+=step){
        evaluate(u); memset(s,0,sizeof(double)*NN);
        for(int j=0;j<=M;j++) for(long l=0;l<NN;l++){
            u128 pos=(u128)pow3[j]*((u128)l*(u128)QF+(u128)u); u128 k0=pos/D;
            double pw=potcell((long)(k0%CELLS));
            // on a cell boundary take the LARGER neighbour here: an upper bound for the potential (and for both one-sided limits)
            if(pos%D==0){ double v=potcell((long)((k0+CELLS-1)%CELLS)); if(v>pw)pw=v; }
            s[l]+=cabs(buf[(long)j*NN+l])*pw;
        }
        double tot=0; for(long l=0;l<NN;l++)tot+=pow(s[l],r); tot=pow(tot,1/r);
        // source potential: smaller neighbour on a boundary (the definition); cells of t have width QF/256
        u128 cu=(u128)u*CELLS/QF; double pp=potcell((long)cu);
        if(((u128)u*CELLS)%QF==0 && u>0){ double v=potcell((long)cu-1); if(v<pp)pp=v; }
        fprintf(out,"%lu\t%.15g\t%.15g\n",u,tot,pp); fflush(out);
    }
    fclose(out); return 0;
}
