"""Exhaust all pairs of labels on each reflected profile's parameter circle."""
import json
from certify import arb, arb_mat, ctx, certify, profiles, here, exactbounds


def pos(z):
    p,q,t=z[2:];s,c=t.sin(),t.cos()
    return -q*s-p*c,q*c-p*s


def tangent(z):return -z[4].sin(),z[4].cos()


def unions(xs):
    v=xs[0]
    for x in xs[1:]:v=v.union(x)
    return v


def crossing_check(idx,steps=256,order=16):
    boxes,nodes,info=certify(idx,steps,order);n=steps;N=2*n
    ell=arb(profiles[idx][1][2])+arb(0,arb(1)/2**40);h=ell/n
    def node(i):
        i%=N
        if i<=n:return pos(nodes[i])
        x,y=pos(nodes[N-i]);return x,-y
    T=[tangent(boxes[i]) for i in range(n)]
    T+= [(-a,b) for a,b in T[::-1]]
    delta=arb(0).union(h)
    hulls=[tuple(a+delta*b for a,b in zip(node(i),T[i])) for i in range(N)]
    K=max(abs(B[0]).upper() for B in boxes)
    assert h*K < arb.pi()/2
    possible=set()
    for i in range(N):
        for j in range(i+1,N):
            if (min(j-i,N-(j-i))+1)*h*K < arb.pi()/2:continue
            if all(a.overlaps(b) for a,b in zip(hulls[i],hulls[j])):possible.add((i,j))
    groups=[]
    while possible:
        todo=[possible.pop()]; group=[]
        while todo:
            i,j=todo.pop();group.append((i,j))
            for ii in (i-1,i,i+1):
                for jj in (j-1,j,j+1):
                    if (ii,jj) in possible:possible.remove((ii,jj));todo.append((ii,jj))
        groups.append(group)
    checks=[];ranges=[]
    for group in groups:
        axes=list(zip(*group));mid=[(min(v)+max(v)+1)//2 for v in axes]
        rad=[max(c-min(v),max(v)+1-c)+1 for c,v in zip(mid,axes)]
        ran=[(a-r,a+r) for a,r in zip(mid,rad)]
        assert all(0<a<b<N for a,b in ran)
        J=arb_mat([[unions([T[i][k] for i in range(*ran[0])])*h,
                    -unions([T[j][k] for j in range(*ran[1])])*h] for k in (0,1)])
        det=J.det();assert abs(det)>0
        C=arb_mat([[J[i,j].mid() for j in (0,1)] for i in (0,1)]).inv()
        C=arb_mat([[C[i,j].mid() for j in (0,1)] for i in (0,1)]);assert abs(C.det())>0
        D=arb_mat([[1,0],[0,1]])-C*J
        val=arb_mat([[a-b] for a,b in zip(node(mid[0]),node(mid[1]))]);CF=C*val
        rate=max(((abs(CF[i,0])+sum(abs(D[i,j])*rad[j] for j in (0,1)))/rad[i]).upper() for i in (0,1))
        assert rate<1,(idx,mid,rad,str(rate))
        checks.append(dict(label_intervals=ran,contraction_and_shift=exactbounds(rate),transversality=exactbounds(det)))
        ranges.extend(ran)
    ranges.sort();assert all(b<c for (_,b),(c,_) in zip(ranges,ranges[1:])),ranges
    assert len(groups)==[2,4,7,9][idx]
    info['ordinary_double_points']=len(groups);info['crossing_certificates']=checks
    (here/f'profile{idx}.json').write_text(json.dumps(info,indent=2)+'\n')
    print('verified',idx,len(groups),'ordinary double points',flush=True)


if __name__=='__main__':
    import sys
    ctx.prec=192;crossing_check(int(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 256)
