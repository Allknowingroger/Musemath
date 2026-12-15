import numpy as np
from hh_fast import flow, f
from scipy.optimize import fsolve
N=6000
# seed orbit at J=6.265 from continuation
y=np.array([0.25433658,0.35729184,0.44349241]); Tguess=19.597145106
def P_and_DP(y,J,Tg):
    x0=np.concatenate([[20.],y])
    xT,M=flow(x0,Tg,J,N)
    # correct return time: tau s.t. u=20, one Newton + short flow
    for _ in range(3):
        tau=(20-xT[0])/f(xT,J)[0]
        if abs(tau)<1e-13: break
        xT2,M2=flow(xT,tau,J,300)
        M=M2@M; xT=xT2; Tg=Tg+tau
    fx=f(xT,J)
    Proj=np.eye(4)-np.outer(fx,np.array([1.,0,0,0]))/fx[0]
    DP=(Proj@M)[1:,1:]
    return xT[1:],DP,Tg,xT,M
y1,DP,Tg,xT,M=P_and_DP(y,6.265,Tguess)
print("seed return res",y1-y,"T",Tg,"DP mults",np.linalg.eigvals(DP))
ev,evec=np.linalg.eig(DP); k=np.argmax(np.abs(ev))
v=np.real(evec[:,k]); v/=np.linalg.norm(v); c=v.copy()
print("seed nontrivial mult",ev[k],"v",v)
state={'Tg':Tg}
def fold_res(z):
    y,J,v=z[:3],z[3],z[4:7]
    y1,DP,Tg,_,_=P_and_DP(y,J,state['Tg']); state['Tg']=Tg
    return np.concatenate([y1-y,(DP-np.eye(3))@v,[c@v-1]])
z0=np.concatenate([y,[6.265],v])
z=z0.copy()
for it in range(25):
    r=fold_res(z); nr=np.linalg.norm(r)
    print(it,"|r|",nr,"J",z[3],flush=True)
    if nr<1e-9: break
    Jm=np.zeros((7,7))
    for i in range(7):
        e=1e-7 if i==3 else 1e-6
        zp=z.copy(); zp[i]+=e
        Jm[:,i]=(fold_res(zp)-r)/e
    step=np.linalg.solve(Jm,-r)
    lam=1.0
    if abs(step[3])>0.01: lam=0.01/abs(step[3])
    for _ in range(15):
        try:
            rn=np.linalg.norm(fold_res(z+lam*step))
        except Exception:
            rn=np.inf
        if rn<nr: break
        lam/=2
    z=z+lam*step
ier=1
r=fold_res(z); y,Jf,v=z[:3],z[3],z[4:7]
y1,DP,Tg,xT,M=P_and_DP(y,Jf,state['Tg'])
print(f"\nFOLD ier={ier} |res|={np.linalg.norm(r):.3e}")
print(f"J_LPC={Jf:.12f}\nT={Tg:.12f}\ny(m,h,n)={y}\nv={v}")
print("DP mults",np.linalg.eigvals(DP))
print("full mults",sorted(np.linalg.eigvals(M),key=lambda z:-abs(z)))
evl,evecl=np.linalg.eig(DP.T); kw=np.argmax(np.abs(evl))
w=np.real(evecl[:,kw]); w=w/(w@v); print("w",w)
def P(y,J):
    return P_and_DP(y,J,state['Tg'])[0]
for eps in [1e-3,3e-4,1e-4,3e-5]:
    xp=P(y+eps*v,Jf); xm=P(y-eps*v,Jf)
    print(f"eps={eps:g} a=0.5*w.d2P={0.5*w@((xp-2*y+xm)/eps**2):.6f} w.dP(v)={w@((xp-xm)/(2*eps)):.6f}")
for dJ in [1e-4,3e-5,1e-5]:
    xp=P(y,Jf+dJ); xm=P(y,Jf-dJ)
    print(f"dJ={dJ:g} w.dP/dJ={w@((xp-xm)/(2*dJ)):.6f}")
np.savez('hh_fold_numeric.npz',y=y,T=Tg,J=Jf,v=v,w=w,DP=DP)
