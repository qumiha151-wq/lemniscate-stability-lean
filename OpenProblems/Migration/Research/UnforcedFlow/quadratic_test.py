"""Reproducible integer witnesses for the quadratic comparison.

Use Python with python-flint. Every norm test uses integer arithmetic.
"""
from pathlib import Path
import hashlib
import json
import sys

here = Path(__file__).resolve().parent
source_path = here.parents[1] / "Migration/FourierEarly000Angle.lean"
if not source_path.is_file():
    sys.path.insert(0, str(here.parent/"migration_residual_integer"))
    source_path = here.parents[2]/"outputs/open-problems/Migration/Migration/FourierEarly000Angle.lean"
from residual_exact import D, J, M, source, clock_rates, pair, product, shift, plus, scale

N = 5400
C = 2*D**2
raw = source(source_path)
rates = clock_rates()


def entries(t, k):
    for n in range(-M, M+1):
        a, b = raw.get((t,n), (0,0))
        if k == 1:
            yield -n*b, n*a
        if k == 2:
            yield -n*n*a, -n*n*b
        if k == 4:
            a, b = n**4*a, n**4*b
            for j in range(t+1,J+1,2):
                c, d = raw.get((j,n), (0,0))
                a += 2*rates[j][t]*c
                b += 2*rates[j][t]*d
            yield a, b


def centred(ps):
    assert ps[0][1] == 0
    return pair([(a,-b) for a,b in reversed(ps[1:])] + ps)


def round_to_D(a, bits, n=1):
    z = C*n//(1<<bits)
    return ((a+z//2)//z)*(D//(1<<bits))


def witness(data, bits, primitive=False):
    out = []
    for r,i in data[:J+1]:
        pos = []
        for n in range(N+1):
            x, y = int(r[2*N+n]), int(i[2*N+n])
            if primitive:
                pos.append((round_to_D(y,bits,n),round_to_D(-x,bits,n)) if n else (0,0))
            else:
                pos.append((round_to_D(x,bits),round_to_D(y,bits)))
        out.append(centred(pos))
    return out


def mean_witness(data):
    return [round_to_D(int(r[2*N]),40) for r,_ in data[:J+1]]


def derivative_mean(q,means):
    return [centred([(a,0)]+[(-n*int(i[N+n]), n*int(r[N+n])) for n in range(1,N+1)])
            for (r,i),a in zip(q,means)]


def check_rows(data, zero=False):
    assert len(data)==J+1
    count, twice_cost, digest = 0, 0, hashlib.sha256()
    for t,(r,i) in enumerate(data):
        assert max(len(r),len(i))<=2*N+1
        if zero:
            assert r[N]==i[N]==0
        for n in range(N+1):
            x, y = int(r[N+n]),int(i[N+n])
            assert int(r[N-n])==x and int(i[N-n])==-y
            if x or y:
                digest.update(f"{t},{n},{x},{y}\n".encode("ascii"))
                count += 1
            w = (2 if t else 1)*(2 if n else 1)
            twice_cost += w*(2*(abs(x)+abs(y))-min(abs(x),abs(y)))
    return dict(nonzero_quadrant=count,twice_cost=twice_cost,sha256=digest.hexdigest())


def energy(data,test,bound):
    assert len(data)==2*J+1 and len(test)==J+1
    sums = []
    for j,row in enumerate(data):
        if j<=J:
            row = plus(row,shift(scale(test[j],-2*D),N))
        r,i = row
        assert max(len(r),len(i))<=4*N+1
        total = sum(int(x)**2 for f in row for x in f)
        # A single central real coefficient equals the entire squared norm.
        assert int((r*r-i*i)[4*N])==total
        assert int((r*i)[4*N])==0
        sums.append(total)
    numerator = sums[0]+2*sum(sums[1:])
    assert numerator*bound<=C**2
    return dict(numerator=numerator,denominator=C**2,cap_denominator=bound,per_row=sums)


def execute():
    v,w,left = [[shift(pair(entries(t,k)),N-M) for t in range(J+1)] for k in (1,2,4)]
    # Inputs and witnesses have denominator D. All tests have denominator C.
    sq = [scale(p,2) for p in product(v,v)]
    u = witness(sq,52)
    stress = [plus(scale(x,2),scale(y,-1)) for x,y in zip(product(w,w),product(u,u))]
    q = witness(stress,40,True)
    means = mean_witness(stress)
    forcing = [plus(scale(x,2),scale(y,-5)) for x,y in zip(product(v,q),product(u,w))]
    for t,p in enumerate(left):
        forcing[t] = plus(forcing[t],shift(scale(p,-2*D),N))
    r = witness(forcing,19)
    rr = check_rows(r)
    assert rr["twice_cost"]<=2*D*42
    return dict(
        archive_sha256=hashlib.sha256(source_path.read_text("utf8").encode("utf8")).hexdigest(),
        input_denominator=D, time_order=J, space_order=N, means=means,
        U=check_rows(u), Q=check_rows(q,True), R=rr,
        first=energy(sq,u,10**24),
        second=energy(stress,derivative_mean(q,means),10**12),
        third=energy(forcing,r,10**6))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O.")
    recorded=here/"quadratic_test.json"
    result=execute()
    if sys.argv[1:]==["--write"]:
        recorded.write_bytes((json.dumps(result,indent=2)+"\n").encode("ascii"))
    else:
        assert result==json.loads(recorded.read_bytes())
    print("Three integer energy bounds and the residual mass bound passed.")
