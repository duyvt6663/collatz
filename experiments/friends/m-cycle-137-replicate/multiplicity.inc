// An optional diagnostic for caps only. Count, for an already certified
// start, the extensions of its N parity bits admitted by the report's
// shorter windows. It has no bearing on the exclusion.
U raw=0;
void multiplicity(const Word &w) {
    int s=0,f=0;
    for(int i=0;i<r-2;i++) {
        s+=w[2*i];
        f+=w[2*i+1];
    }
    if(s+f>=n) {++raw;return;}
    int b0=s+w[2*r-4],e0=w[2*r-3];
    if(b0+e0+f<n) {++raw;return;}
    mpz_class z=-1;
    int a=0,g=0;
    for(int i=0;i<r-2;i++) {
        a+=w[2*i];
        z+=u[a]<<g;
        g+=w[2*i+1];
        if(i<r-3) z-=u[a]<<g;
    }
    int l=min(f,16),h=f<16?16:1;
    z>>=n+f-l;
    mpz_fdiv_r_2exp(z.get_mpz_t(),z.get_mpz_t(),64);
    U left=mpz_get_ui(z.get_mpz_t())-bits(s,n-l);
    // Fix b if the parity switches before N. Otherwise try all b
    // compatible with the known N bits. The fall must reach bit N.
    U ways=0;
    for(int d=1;d<=h;d++) {
        int stop=n+1+d;
        U mask=(U(1)<<(l+1+d))-1;
        int last=b0<n-f?b0:stop;
        for(int b=min(b0,n-f);b<=last;b++) {
            int high=d<h?d:max(d,stop-b);
            for(int e=max(d,n-b-f);e<=high;e++) {
                U diff=left+bits(b,n-l)-bits(b,n-l-e);
                ways+=((diff+1)&mask)<=3;
            }
        }
    }
    assert(ways);
    raw+=ways;
}
