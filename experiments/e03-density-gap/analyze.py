
import csv, re, math, json, sys, os
import numpy as np
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
from math import erf, sqrt, log, log2
HERE=os.path.dirname(os.path.abspath(__file__))
def P(f): return os.path.join(HERE,f)
Phi=lambda x: 0.5*(1+erf(x/sqrt(2)))
def Phiinv(p):
    lo,hi=-12,12
    for _ in range(200):
        m=(lo+hi)/2
        if Phi(m)<p: lo=m
        else: hi=m
    return (lo+hi)/2
rows=[]  # k,source,range,c,total,count,frac,lo,hi
stats={}  # (source,k)->(mean_steps, meanZ, sdZ, mean_d)
for r in csv.reader(open(P('exh_results.csv'))):
    if len(r)<6 or r[0]=='k': continue
    k=int(r[0])
    if r[2]=='stats':
        m=re.search(r'meanZ=([-\d.]+) sdZ=([-\d.]+) mean\(steps-10.428lnn\)=([-\d.]+)',r[5])
        stats[('exh_'+r[1],k)]=(float(r[4].split('=')[1]),float(m.group(1)),float(m.group(2)),float(m.group(3)),int(r[3]))
    else:
        tot,cnt=int(r[3]),int(r[4]); rows.append((k,'exhaustive',r[1],r[2],tot,cnt,cnt/tot,'',''))
for r in csv.reader(open(P('mc_results.csv'))):
    if r[0]=='k': continue
    rows.append((int(r[0]),'montecarlo',r[1],r[2],int(r[3]),int(r[4]),float(r[5]),float(r[6]),float(r[7])))
for r in csv.reader(open(P('mc_stats.csv'))):
    k=int(r[0]); stats[('mc_b',k)]=(float(r[2]),float(r[4]),float(r[5]),float(r[3]),int(r[1]))
with open(P('all_numbers.csv'),'w',newline='') as f:
    w=csv.writer(f); w.writerow(['log2N','source','range','c','n_total','n_within','fraction','ci95_lo','ci95_hi'])
    for x in sorted(rows,key=lambda x:(x[0],x[1],x[2],x[3])): w.writerow(x)
with open(P('all_stats.csv'),'w',newline='') as f:
    w=csv.writer(f); w.writerow(['source_range','log2N','n','mean_steps','meanZ','sdZ','mean_steps_minus_10.428_lnn'])
    for (s,k),v in sorted(stats.items(),key=lambda x:(x[0][0],x[0][1])): w.writerow([s,k,v[4],v[0],v[1],v[2],v[3]])
# histograms
def hist(fn):
    H={}
    for r in csv.reader(open(P(fn))):
        H.setdefault(int(r[0]),[]).append((float(r[1]),int(r[2])))
    return H
Hx=hist('exh_hist.csv'); Hm=hist('mc_hist.csv')
# ---- fit: d = steps - 10.428 ln n  ~  m + sigma*sqrt(ln n)*U ; m from exhaustive (stable), sigma from sdZ, U = standardized shape
exm=[stats[('exh_b_N/3_to_N',k)][3] for k in (24,26,28,30,32,34,36)]
M=float(np.mean(exm)); print('m (mean of steps-10.428 ln n, exhaustive k=24..36) = %.4f (range %.4f..%.4f)'%(M,min(exm),max(exm)))
kbig=max(Hm); hb=Hm[kbig]; counts=np.array([c for _,c in hb],float); edges=np.array([z for z,_ in hb])
bw=0.5; cum=np.cumsum(counts)/counts.sum()
mean_h=stats[('mc_b',kbig)][1]
sd_h=stats[('mc_b',kbig)][2]
def emp_cdf_std(u):
    x=u*sd_h+mean_h
    xs=np.append(edges,edges[-1]+bw); cs=np.append(0,cum)
    return float(np.interp(x,xs,cs))
SIG={'lo':16.1,'hi':16.3}
def frac_model(Lv,kind,sig=16.2,m=None):
    m=M if m is None else m
    thr=(10.46-10.428)*Lv-0.5   # steps<=floor(c L)  <=>  d <= (c-10.428)L - ~0.5 (floor)
    z=(thr-m)/(sig*sqrt(Lv))
    return Phi(z) if kind=='gauss' else emp_cdf_std(z)
def solve(p,kind,sig):
    lo,hi=70.0,1e13
    for _ in range(300):
        mid=sqrt(lo*hi)
        if frac_model(mid,kind,sig)<p: lo=mid
        else: hi=mid
    return sqrt(lo*hi)
ext={}
for p in (0.6,0.75,0.9,0.99):
    for kind in ('gauss','empirical'):
        for sn,sig in SIG.items():
            Lv=solve(p,kind,sig); ext[(p,kind,sn)]=Lv/log(2)
            print('extrap p=%.2f %s sigma=%.1f: ln n=%.4g  log2 N=%.4g  (n ~ 10^%.4g)'%(p,kind,sig,Lv,Lv/log(2),Lv/log(10)))
obs100=[r[6] for r in rows if r[0]==100 and r[3]=='10.46' and r[2].startswith('b')][0]
lo_,hi_=-40.0,40.0
for _ in range(200):
    mid=(lo_+hi_)/2
    if frac_model(100*log(2)-0.3,'empirical',16.29,mid)>obs100: lo_=mid
    else: hi_=mid
MFIT=(lo_+hi_)/2; print('m refit so the empirical model matches the 2^100 Monte Carlo fraction: %.3f (exhaustive m = %.3f)'%(MFIT,M))
def solve_m(p,sig,m):
    lo,hi=70.0,1e13
    for _ in range(300):
        mid=sqrt(lo*hi)
        if frac_model(mid,'empirical',sig,m)<p: lo=mid
        else: hi=mid
    return sqrt(lo*hi)
for p in (0.6,0.75,0.9,0.99):
    Lv=solve_m(p,16.3,MFIT); ext[(p,'empirical_mfit','16.3')]=Lv/log(2)
    print('extrap p=%.2f empirical, m refit, sigma=16.3: ln n=%.4g log2 N=%.4g'%(p,Lv,Lv/log(2)))
for k in (30,36,40,50,60,80,100):
    Lv=k*log(2)-0.3
    obs=[r[6] for r in rows if r[0]==k and r[3]=='10.46' and r[2].startswith('b')]
    print('check k=%d model gauss %.4f empirical %.4f observed %s'%(k,frac_model(Lv,'gauss'),frac_model(Lv,'empirical'),obs))
json.dump({'m':M,'sigma_range':SIG,'hist_sd_kbig':sd_h,'kbig':kbig,'extrap_log2N':{'%s_%s_%s'%k:v for k,v in ext.items()}},open(P('fit.json'),'w'),indent=1)
# ---- plot 1: Z distribution
fig,axs=plt.subplots(1,2,figsize=(13,4.8))
sel_ks=[k for k in (30,38) if k in Hx]+[k for k in (40,60,100) if k in Hm]
cols=plt.cm.viridis(np.linspace(0,0.9,len(sel_ks)))
for k,cl in zip(sel_ks,cols):
    h=Hx[k] if (k in Hx and k not in Hm) else Hm[k]; src='exhaustive' if (k in Hx and k not in Hm) else 'Monte Carlo'
    A=6; hh=h[:-1]; hh=hh[:len(hh)//A*A]; cs=np.array([c for _,c in hh],float).reshape(-1,A).sum(1); xs=np.array([z for z,_ in hh]).reshape(-1,A)[:,0]+0.25*A; dens=cs/cs.sum()/(0.5*A)
    axs[0].plot(xs,dens,color=cl,label='N=2^%d (%s)'%(k,src))
axs[0].set_xlim(-45,50); axs[0].set_xlabel('Z = (steps - 10.428 ln n) / sqrt(ln n)'); axs[0].set_ylabel('density')
axs[0].set_title('Distribution of Z at several N (odd n in (N/3, N))'); axs[0].legend(fontsize=8)
kk=kbig; mu=stats[('mc_b',kk)][1]; sg=stats[('mc_b',kk)][2]
xs=np.linspace(-50,50,400); axs[1].plot(xs,np.exp(-(xs-mu)**2/(2*sg**2))/(sg*sqrt(2*np.pi)),'k--',label='Gaussian, same mean/sd (mean %.2f, sd %.2f)'%(mu,sg))
h=Hm[kk]; A=6; hh=h[:-1]; hh=hh[:len(hh)//A*A]; cs=np.array([c for _,c in hh],float).reshape(-1,A).sum(1); xs2=np.array([z for z,_ in hh]).reshape(-1,A)[:,0]+0.25*A; axs[1].bar(xs2,cs/sum(c2 for _,c2 in h)/(0.5*A),width=0.5*A,alpha=0.6,label='N=2^%d Monte Carlo (bins of width 3)'%kk)
axs[1].set_xlim(-50,50); axs[1].set_xlabel('Z'); axs[1].set_title('Shape check at the largest N: Gaussian is a rough fit'); axs[1].legend(fontsize=8)
plt.tight_layout(); plt.savefig(P('z_distribution.png'),dpi=130); plt.close()
# ---- plot 2: fraction vs log2 N
fig,axs=plt.subplots(1,2,figsize=(14,6.2))
ax=axs[0]
for c,mk,lab in (('10.46','o','c = 10.46'),('10.42818','s','c = 10.42818'),('12','^','c = 12'),('20','v','c = 20')):
    xe=[r[0] for r in rows if r[1]=='exhaustive' and r[2].startswith('b') and r[3]==c]; ye=[r[6] for r in rows if r[1]=='exhaustive' and r[2].startswith('b') and r[3]==c]
    xm=[r[0] for r in rows if r[1]=='montecarlo' and r[3]==c]; ym=[r[6] for r in rows if r[1]=='montecarlo' and r[3]==c]
    lo=[r[6]-r[7] for r in rows if r[1]=='montecarlo' and r[3]==c]; hi=[r[8]-r[6] for r in rows if r[1]=='montecarlo' and r[3]==c]
    l,=ax.plot(xe,ye,mk+'-',ms=4,label=lab+' (exhaustive)')
    ax.errorbar(xm,ym,yerr=[lo,hi],fmt=mk+'--',color=l.get_color(),mfc='white',ms=5,capsize=3,label=lab+' (Monte Carlo, 95% CI)')
xx=np.linspace(20,100,100); ax.plot(xx,[frac_model(k*log(2)-0.3,'gauss') for k in xx],'k:',lw=1,label='Gaussian model, c = 10.46')
ax.axhline(0.5,color='grey',lw=0.6); ax.set_xlabel('log2 N'); ax.set_ylabel('fraction of odd n in (N/3, N) within c ln n steps'); ax.set_ylim(0.3,1.0)
ax.set_title('Measured fraction within the clock'); ax.legend(fontsize=7,ncol=2,loc='upper center',bbox_to_anchor=(0.5,-0.13))
ax.text(0.02,0.78,'Proven lower bounds (as log2 of the fraction):\n  Mazur / Lau, c = 10.46: about -2^(2^163)\n  Banthia, c = 10.42818: -862,127,422\nBoth are astronomically small; measured is about 0.5.',transform=ax.transAxes,fontsize=7.5,va='center',bbox=dict(fc='white',ec='grey'))
ax=axs[1]
xx=np.logspace(np.log10(20),7,400)
for kind,ls in (('gauss','-'),('empirical','--')):
    ax.plot(xx,[frac_model(k*log(2)-0.3,kind) for k in xx],ls,label='extrapolation, %s shape, sigma 16.2'%kind)
ax.axvline(100,color='red',lw=0.6)
xe=[r[0] for r in rows if r[1]!='' and r[3]=='10.46' and r[2].startswith('b')]; ye=[r[6] for r in rows if r[3]=='10.46' and r[2].startswith('b')]
ax.plot(xe,ye,'ko',ms=4,label='measured (exhaustive and Monte Carlo)')
for p in (0.9,0.99): ax.axhline(p,color='grey',lw=0.6); 
ax.set_xscale('log'); ax.set_xlabel('log2 N (log scale)'); ax.set_ylabel('fraction within 10.46 ln n steps'); ax.set_ylim(0.4,1.0)
ax.set_title('EXTRAPOLATION, not data: where 90% and 99% would be'); ax.legend(fontsize=8,loc='lower right')
plt.tight_layout(); plt.savefig(P('fraction_vs_log2N.png'),dpi=130); plt.close()
print('done')
