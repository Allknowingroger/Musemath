"""Validated-enclosure sizing attempt: naive interval RK4 (mpmath.iv) over one
period from a small box at the numerical fold, plus defect/Lipschitz estimates.
This measures wrapping; it is NOT a certificate."""
import numpy as np, time
from mpmath import iv, mp
mp.dps=30; iv.dps=30
d=np.load('hh_fold_numeric.npz'); y,T,J=d['y'],float(d['T']),float(d['J'])
print("fold y",y,"T",T,"J",J)
def iv_rates(u):
    am=iv.mpf('0.1')*(25-u)/(iv.exp((25-u)/10)-1)
    bm=4*iv.exp(-u/18); ah=iv.mpf('0.07')*iv.exp(-u/20)
    bh=1/(iv.exp((30-u)/10)+1)
    an=iv.mpf('0.01')*(10-u)/(iv.exp((10-u)/10)-1)
    bn=iv.mpf('0.125')*iv.exp(-u/80)
    return am,bm,ah,bh,an,bn
def iv_f(x,Ji):
    u,m,h,n=x; am,bm,ah,bh,an,bn=iv_rates(u)
    return [Ji-120*m**3*h*(u-115)-36*n**4*(u+12)-iv.mpf('0.3')*(u-iv.mpf('10.613')),
            am*(1-m)-bm*m, ah*(1-h)-bh*h, an*(1-n)-bn*n]
def width(x): return float(x.b-x.a)
for r in [1e-12,1e-9,1e-6]:
  for N in [1000,2000,4000]:
    x=[iv.mpf([20,20])]+[iv.mpf([float(yi)-r,float(yi)+r]) for yi in y]
    Ji=iv.mpf([J,J]); h=T/N; t0=time.time(); blew=None
    for i in range(N):
        k1=iv_f(x,Ji)
        k2=iv_f([x[j]+h/2*k1[j] for j in range(4)],Ji)
        k3=iv_f([x[j]+h/2*k2[j] for j in range(4)],Ji)
        k4=iv_f([x[j]+h*k3[j] for j in range(4)],Ji)
        x=[x[j]+h/6*(k1[j]+2*k2[j]+2*k3[j]+k4[j]) for j in range(4)]
        if max(width(xj) for xj in x)>1.0:
            blew=(i,(i+1)*h); break
    print(f"r={r:g} N={N} time={time.time()-t0:.1f}s widths={[f'{width(xj):.3e}' for xj in x]} blew={blew}",flush=True)
