#!/usr/bin/env python3
"""Certified lower bound d_and >= 7 for and-nets with no local negative
cycle and no fixed point; with the cited upper bound 12 (Ruet, via the
problem brief) this gives the interval [7, 12].

Method: exact SAT encoding (see README.md) of "there is an and-net in
dimension n with no fixed point and no local negative cycle", solved by
the bundled CDCL solver below (standard library only).  The encoding is
proved UNSAT for n = 1..5 directly, and for n = 6 under the additional
column-nonempty clauses justified in README.md (an unused variable could
be deleted, giving a 5-dimensional example, which the n = 5 case rules
out).  For n = 6 the search is split by the number of positive diagonal
entries (diagonal entries are sorted by symmetry breaking, and negative
diagonal entries are impossible); the all-zero-diagonal case is split
further over the 3^5 possible first rows.  Every case is UNSAT.
Symmetry-breaking clauses only discard permuted copies.
"""
import itertools
import heapq, time
class CDCL:
    def __init__(self, clauses, nvars, priority=0):
        self.priority=priority
        self.clauses=[list(c) for c in clauses]
        self.nvars=nvars
        self.assign=[0]*(nvars+1); self.level=[0]*(nvars+1); self.reason=[-1]*(nvars+1)
        self.phase=[1]*(nvars+1)
        self.activity=[0.0]*(nvars+1)
        for c in self.clauses:
            for l in c: self.activity[abs(l)]+=1.0
        self.var_inc=1.0
        self.off=nvars+1
        self.watch=[[] for _ in range(2*nvars+3)]
        for idx,c in enumerate(self.clauses):
            self.watch[c[0]+self.off].append(idx)
            if len(c)>1: self.watch[c[1]+self.off].append(idx)
        self.trail=[]; self.trail_lim=[]; self.qhead=0
        for v in range(1,priority+1): self.activity[v]*=10.0
        self.heap=list(range(1,nvars+1)); self.heap_pos=[0]*(nvars+1)
        self.heap.sort(key=lambda v:-self.activity[v])
        for idx,v in enumerate(self.heap): self.heap_pos[v]=idx
        self.pheap=[]
        self.conflicts=0; self.decisions=0; self.propagations=0
        self.learnt_start=len(self.clauses)
        self.lbd=[0]*len(self.clauses)
        self.seen=[False]*(nvars+1)
    def heap_up(self,v):
        heap=self.heap; pos=self.heap_pos; act=self.activity
        i=pos[v]
        if i<0: return
        while i>0:
            parent=(i-1)//2
            if act[heap[parent]]>=act[v]: break
            heap[i]=heap[parent]; pos[heap[i]]=i; i=parent
        heap[i]=v; pos[v]=i
    def heap_insert(self,v):
        if self.heap_pos[v]>=0: return
        self.heap_pos[v]=len(self.heap); self.heap.append(v); self.heap_up(v)
    def heap_pop(self):
        heap=self.heap; pos=self.heap_pos; act=self.activity
        top=heap[0]; last=heap.pop(); pos[top]=-1
        if heap:
            heap[0]=last; pos[last]=0; i=0
            while True:
                l=2*i+1; r=l+1; m=i
                if l<len(heap) and act[heap[l]]>act[heap[m]]: m=l
                if r<len(heap) and act[heap[r]]>act[heap[m]]: m=r
                if m==i: break
                heap[i],heap[m]=heap[m],heap[i]; pos[heap[i]]=i; pos[heap[m]]=m; i=m
        return top
    def enqueue(self,l,reason=-1):
        v=l if l>0 else -l; val=1 if l>0 else -1
        a=self.assign[v]
        if a!=0: return a==val
        self.assign[v]=val; self.phase[v]=val
        self.level[v]=len(self.trail_lim); self.reason[v]=reason
        self.trail.append(l); return True
    def propagate(self):
        assign=self.assign; clauses=self.clauses; watch=self.watch; off=self.off
        trail=self.trail; level=self.level; reason=self.reason; phase=self.phase
        cur_level=len(self.trail_lim)
        while self.qhead<len(trail):
            p=trail[self.qhead]; self.qhead+=1; self.propagations+=1
            ws=watch[-p+off]; i=0; wlen=len(ws)
            while i<wlen:
                idx=ws[i]; c=clauses[idx]
                if len(c)==2:
                    # binary: other literal must hold
                    other=c[0] if c[1]==-p else c[1]
                    v=other if other>0 else -other
                    a=assign[v]
                    if a==0:
                        val=1 if other>0 else -1
                        assign[v]=val; phase[v]=val; level[v]=cur_level; reason[v]=idx
                        trail.append(other)
                    elif (a if other>0 else -a)==-1:
                        return idx
                    i+=1; continue
                if len(c)==1:
                    l=c[0]; a=assign[l if l>0 else -l]
                    if (a if l>0 else -a)==-1: return idx
                    i+=1; continue
                if c[0]==-p: c[0],c[1]=c[1],c[0]
                if c[1]!=-p:
                    i+=1; continue
                l0=c[0]; a0=assign[l0 if l0>0 else -l0]
                if (a0 if l0>0 else -a0)==1:
                    i+=1; continue
                found=False
                for k in range(2,len(c)):
                    lk=c[k]; ak=assign[lk if lk>0 else -lk]
                    if (ak if lk>0 else -ak)!=-1:
                        c[1],c[k]=lk,c[1]
                        watch[lk+off].append(idx)
                        wlen-=1; ws[i]=ws[wlen]; ws.pop(); found=True; break
                if found: continue
                if (a0 if l0>0 else -a0)==-1: return idx
                v=l0 if l0>0 else -l0; val=1 if l0>0 else -1
                assign[v]=val; phase[v]=val; level[v]=cur_level; reason[v]=idx
                trail.append(l0); i+=1
        return -1
    def cancel_until(self,level):
        if len(self.trail_lim)<=level: return
        target=self.trail_lim[level]
        for l in self.trail[target:]:
            v=l if l>0 else -l; self.assign[v]=0; self.reason[v]=-1
            self.heap_insert(v)
        del self.trail[target:]; del self.trail_lim[level:]
        if self.qhead>len(self.trail): self.qhead=len(self.trail)
    def analyze(self,confl_idx):
        learnt=[0]; seen=self.seen; level=self.level; activity=self.activity
        pathC=0; p=0; idx=len(self.trail)-1; c=self.clauses[confl_idx]
        cur_level=len(self.trail_lim); var_inc=self.var_inc
        while True:
            for l in c:
                if l==p: continue
                v=l if l>0 else -l
                if not seen[v] and level[v]>0:
                    seen[v]=True; activity[v]+=var_inc; self.heap_up(v)
                    if level[v]>=cur_level: pathC+=1
                    else: learnt.append(l)
            while not seen[abs(self.trail[idx])]: idx-=1
            p=self.trail[idx]; idx-=1
            seen[abs(p)]=False; pathC-=1
            if pathC<=0: break
            c=self.clauses[self.reason[abs(p)]]
        learnt[0]=-p
        self.var_inc*=1.02
        if self.var_inc>1e100:
            for v in range(1,self.nvars+1): activity[v]*=1e-100
            self.var_inc*=1e-100
        # learnt clause minimization (self-subsuming resolution)
        orig_tail=learnt[1:]
        if len(learnt)>2:
            abstract={self.level[abs(l)] for l in learnt[1:]}
            def redundant(lit):
                stack=[lit]; visited=set()
                while stack:
                    q=stack.pop(); r=self.reason[abs(q)]
                    if r<0: return False
                    for l in self.clauses[r]:
                        if l==q: continue
                        v=abs(l)
                        if self.level[v]==0 or seen[v]: continue
                        if v in visited: continue
                        if self.level[v] not in abstract: return False
                        visited.add(v); stack.append(l)
                return True
            kept=[learnt[0]]
            for l in learnt[1:]:
                if not redundant(l): kept.append(l)
            learnt=kept
        for l in orig_tail: seen[abs(l)]=False
        bt=0
        for l in learnt[1:]:
            lv=level[abs(l)]
            if lv>bt: bt=lv
        return learnt,bt
    def reduce_db(self):
        # called at level 0; keep learnt clauses with small LBD, delete half of the rest
        learnt_idx=list(range(self.learnt_start,len(self.clauses)))
        if len(learnt_idx)<20000: return
        learnt_idx.sort(key=lambda i:(self.lbd[i],len(self.clauses[i])))
        keep=set(learnt_idx[:len(learnt_idx)//2])
        # keep reasons of level-0 trail
        for l in self.trail:
            r=self.reason[abs(l)]
            if r>=self.learnt_start: keep.add(r)
        new_clauses=self.clauses[:self.learnt_start]; new_lbd=self.lbd[:self.learnt_start]
        remap={}
        for i in range(self.learnt_start,len(self.clauses)):
            if i in keep:
                remap[i]=len(new_clauses); new_clauses.append(self.clauses[i]); new_lbd.append(self.lbd[i])
        self.clauses=new_clauses; self.lbd=new_lbd
        for l in self.trail:
            r=self.reason[abs(l)]
            if r>=self.learnt_start: self.reason[abs(l)]=remap.get(r,-1)
        self.watch=[[] for _ in range(2*self.nvars+3)]
        for idx,c in enumerate(self.clauses):
            self.watch[c[0]+self.off].append(idx)
            if len(c)>1: self.watch[c[1]+self.off].append(idx)
    def pick_var(self):
        assign=self.assign
        while self.heap:
            v=self.heap_pop()
            if assign[v]==0: return v
        return 0
    def solve(self,time_limit=540):
        t0=time.time()
        for c in self.clauses[:self.learnt_start]:
            if len(c)==1:
                if not self.enqueue(c[0],-2): return False
        if self.propagate()!=-1: return False
        luby=[1,1,2,1,1,2,4,1,1,2,1,1,2,4,8,1,1,2,1,1,2,4,1,1,2,1,1,2,4,8,16]
        restart_idx=0; conflicts_at_restart=0
        while True:
            confl=self.propagate()
            if confl!=-1:
                self.conflicts+=1
                if len(self.trail_lim)==0: return False
                learnt,bt=self.analyze(confl)
                self.cancel_until(bt)
                idx=len(self.clauses); self.clauses.append(learnt)
                self.lbd.append(len({self.level[abs(l)] for l in learnt}))
                self.watch[learnt[0]+self.off].append(idx)
                if len(learnt)>1:
                    mi=1; ml=self.level[abs(learnt[1])]
                    for k in range(2,len(learnt)):
                        lv=self.level[abs(learnt[k])]
                        if lv>ml: ml=lv; mi=k
                    learnt[1],learnt[mi]=learnt[mi],learnt[1]
                    self.watch[learnt[1]+self.off].append(idx)
                self.enqueue(learnt[0],idx)
                if self.conflicts-conflicts_at_restart>=200*luby[restart_idx%len(luby)]:
                    restart_idx+=1; conflicts_at_restart=self.conflicts
                    self.cancel_until(0)
                    self.reduce_db()
                if self.conflicts%20000==0 and time.time()-t0>time_limit:
                    return None
            else:
                v=self.pick_var()
                if v==0: return True
                self.decisions+=1
                self.trail_lim.append(len(self.trail))
                self.enqueue(v if self.phase[v]>0 else -v,-1)
# clause deletion added via subclass in scratch tests

# Shared encoding builder (scratch; run.py will embed its own copy)
import itertools
def build_clauses(n, colne):
    P=lambda i,j:1+i*n+j; N=lambda i,j:1+n*n+i*n+j
    T=lambda x,i:1+2*n*n+x*n+i; A=lambda x,i:1+2*n*n+(1<<n)*n+x*n+i
    clauses=[]
    for i in range(n):
        for j in range(n): clauses.append([-P(i,j),-N(i,j)])
    for x in range(1<<n):
        xb=[(x>>j)&1 for j in range(n)]
        clauses.append([-T(x,0)]); clauses.append([A(x,i) for i in range(n)])
        for i in range(n):
            if xb[i]==1:
                clauses.append([-A(x,i)]+[(P(i,j) if xb[j]==0 else N(i,j)) for j in range(n)])
            else:
                for j in range(n): clauses.append([-A(x,i),-(P(i,j) if xb[j]==0 else N(i,j))])
            for j in range(n):
                uns=[(P(i,k) if xb[k]==0 else N(i,k)) for k in range(n) if k!=j]
                clauses.append([-P(i,j)]+uns+[-T(x,i),T(x,j)])
                clauses.append([-P(i,j)]+uns+[T(x,i),-T(x,j)])
                clauses.append([-N(i,j)]+uns+[T(x,i),T(x,j)])
                clauses.append([-N(i,j)]+uns+[-T(x,i),-T(x,j)])
    for i in range(n): clauses.append([-N(i,i)])
    for i in range(n-1):
        clauses.append([-P(i,i),P(i+1,i+1)]); clauses.append([P(i,i),N(i,i),-N(i+1,i+1)])
    if colne:
        for j in range(n): clauses.append([v for i in range(n) for v in (P(i,j),N(i,j))])
    # lex-leader symmetry breaking
    perms=[]
    for s in range(n-1):
        p=list(range(n)); p[s],p[s+1]=p[s+1],p[s]; perms.append(p)
    if n==6: perms += [[1,2,3,4,5,0],[5,4,3,2,1,0],[1,0,3,2,5,4],[2,3,4,5,0,1]]
    seq=[v for i in range(n) for j in range(n) for v in (P(i,j),N(i,j))]
    top=10000
    for perm in perms:
        bseq=[v for i in range(n) for j in range(n) for v in (P(perm[i],perm[j]),N(perm[i],perm[j]))]
        e=[top+k for k in range(len(seq)+1)]; top+=len(seq)+1
        clauses.append([e[0]])
        for k,(a,b) in enumerate(zip(seq,bseq)):
            if a==b:
                clauses.append([-e[k+1],e[k]]); clauses.append([-e[k],e[k+1]]); continue
            clauses += [[-e[k+1],e[k]],[-e[k+1],-a,b],[-e[k+1],a,-b],
                        [-e[k],a,b,e[k+1]],[-e[k],-a,-b,e[k+1]],[-e[k],-a,b]]
    # compact remap
    remap={}; out=[]; nxt=0
    for c in clauses:
        nc=[]
        for l in c:
            v=abs(l)
            if v not in remap: nxt+=1; remap[v]=nxt
            nc.append(remap[v] if l>0 else -remap[v])
        out.append(nc)
    return out,nxt


def prove_unsat(clauses, nvars, priority, label):
    solver = CDCL(clauses, nvars, priority=priority)
    result = solver.solve(time_limit=560)
    print(f"{label}: satisfiable={result} conflicts={solver.conflicts}")
    assert result is False, f"unexpected example or timeout: {label}"
    return solver.conflicts

def main():
    total = 0
    for n in range(1, 6):
        clauses, nvars = build_clauses(n, colne=False)
        total += prove_unsat(clauses, nvars, 2 * n * n, f"n={n}")
    n = 6
    clauses, nvars = build_clauses(n, colne=True)
    # Row variables are ids 1..2n^2 after remapping, in the order
    # P(0,0), N(0,0), P(0,1), N(0,1), ... (first clauses of the encoding).
    P = lambda i, j: 1 + 2 * (i * n + j)
    N = lambda i, j: 2 + 2 * (i * n + j)
    for k in range(1, 7):
        assum = [P(i, i) if i >= n - k else -P(i, i) for i in range(n)]
        total += prove_unsat(clauses + [[a] for a in assum], nvars,
                              2 * n * n, f"n=6 diagpos={k}")
    cubes = 0
    for pat in itertools.product([-1, 0, 1], repeat=n - 1):
        assum = [-P(0, 0)]
        for j, v in enumerate(pat, 1):
            if v == 1:
                assum += [P(0, j), -N(0, j)]
            elif v == -1:
                assum += [N(0, j), -P(0, j)]
            else:
                assum += [-P(0, j), -N(0, j)]
        solver = CDCL(clauses + [[a] for a in assum], nvars, priority=2 * n * n)
        result = solver.solve(time_limit=560)
        assert result is False, f"unexpected example or timeout: cube {pat}"
        total += solver.conflicts; cubes += 1
    print(f"n=6 diagpos=0: {cubes} first-row cubes, all UNSAT")
    print(f"total conflicts {total}")
    print("no and-net example in dimension <= 6, so d_and >= 7; "
          "upper bound 12 cited from the brief (Ruet)")
    print('{"interval": ["7", "12"]}')

if __name__ == "__main__":
    main()
