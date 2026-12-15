"""Fast fixed-step RK4 HH flow + variational, own code. Float numerics only."""
import numpy as np, math, time
gNa,gK,gl,ENa,EK,El=120.,36.,0.3,115.,-12.,10.613
def rates(u):
    am=0.1*(25-u)/math.expm1((25-u)/10) if abs(25-u)>1e-7 else 1.0
    bm=4*math.exp(-u/18); ah=0.07*math.exp(-u/20)
    bh=1/(math.exp((30-u)/10)+1)
    an=0.01*(10-u)/math.expm1((10-u)/10) if abs(10-u)>1e-7 else 0.1
    bn=0.125*math.exp(-u/80)
    return am,bm,ah,bh,an,bn
def f(x,J):
    u,m,h,n=x; am,bm,ah,bh,an,bn=rates(u)
    return np.array([J-gNa*m**3*h*(u-ENa)-gK*n**4*(u-EK)-gl*(u-El),
                     am*(1-m)-bm*m, ah*(1-h)-bh*h, an*(1-n)-bn*n])
def jac(x):
    u,m,h,n=x; am,bm,ah,bh,an,bn=rates(u); e=1e-6
    d=[(b-a)/(2*e) for a,b in zip(rates(u-e),rates(u+e))]
    A=np.zeros((4,4))
    A[0,0]=-(gNa*m**3*h+gK*n**4+gl); A[0,1]=-gNa*3*m*m*h*(u-ENa)
    A[0,2]=-gNa*m**3*(u-ENa); A[0,3]=-gK*4*n**3*(u-EK)
    A[1,0]=d[0]*(1-m)-d[1]*m; A[1,1]=-(am+bm)
    A[2,0]=d[2]*(1-h)-d[3]*h; A[2,2]=-(ah+bh)
    A[3,0]=d[4]*(1-n)-d[5]*n; A[3,3]=-(an+bn)
    return A
def flow(x0,T,J,N=8000,variational=True):
    x=np.array(x0,float); M=np.eye(4); h=T/N
    def aug(x,M):
        return f(x,J), jac(x)@M
    for i in range(N):
        k1x,k1M=aug(x,M)
        k2x,k2M=aug(x+h/2*k1x,M+h/2*k1M)
        k3x,k3M=aug(x+h/2*k2x,M+h/2*k2M)
        k4x,k4M=aug(x+h*k3x,M+h*k3M)
        x=x+h/6*(k1x+2*k2x+2*k3x+k4x)
        if variational: M=M+h/6*(k1M+2*k2M+2*k3M+k4M)
    return x,M
if __name__=='__main__':
    x0=np.array([20.,0.24035752,0.38582317,0.4282067]); T=14.6362099898
    for N in [2000,4000,8000,16000,32000]:
        t=time.time(); x,M=flow(x0,T,10.0,N); print(N, f"{time.time()-t:.2f}s",
              "res",np.linalg.norm(x-x0),"mults",np.round(sorted(np.linalg.eigvals(M),key=lambda z:-abs(z)),8))
