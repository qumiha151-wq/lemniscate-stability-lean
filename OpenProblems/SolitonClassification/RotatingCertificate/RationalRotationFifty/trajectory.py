"""Validated nodal Taylor polynomials for the two halves of the -51/50 orbit."""
import argparse
import hashlib
import json
from math import isqrt
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
source = here.parent / "classification_odd_branch_interval" / "validated_metric_shoot.py"
sys.path.insert(0, str(source.parent))
from validated_metric_shoot import ROWS, full_matrix, matrix_norm, step, vmax
from flint import arb, ctx


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def evaluate(sign):
    if not __debug__:
        raise RuntimeError("Use ordinary Python assertion checking.")
    ctx.dps = 85
    count, order = 4000, 60
    center_hash = digest(here / "frozen.json")
    seed = json.loads((here / "frozen.json").read_bytes())
    k, p, half, alpha, b = map(arb, seed["center"])
    e, g = map(arb, seed["phase"])
    initial = [k, alpha*e/8, p, alpha*g, b, arb(0)]
    state = [x.mid() for x in initial]
    sens = [[arb(int(row == col)) for col in range(5)] for row in ROWS]
    h = sign*half/count
    ratio = 18*abs(h)
    tail = 10*ratio**(order+1)/(1-ratio)
    var_tail = ratio**(order+1)*((2*order+3)/(1-ratio)+2*ratio/(1-ratio)**2)
    xjump = mjump = max_matrix = max_inverse = arb(0)
    max_state = [arb(0) for x in state]
    inflation = arb("1e-18")
    prime_nodes = {}
    for divisor in range(2, 301):
        if all(divisor % i for i in range(2, isqrt(divisor)+1)):
            node = (4*count+divisor)//(2*divisor)
            prime_nodes.setdefault(node, []).append(divisor)
    gaps = {}
    for j in range(count+1):
        for i,x in enumerate(state):
            max_state[i] = max_state[i].max(abs(x))
        matrix = full_matrix(sens)
        norm, inv_norm = matrix_norm(matrix), matrix_norm(matrix.inv())
        max_matrix, max_inverse = max_matrix.max(norm), max_inverse.max(inv_norm)
        if sign == 1:
            for divisor in prime_nodes.get(j, []):
                dt = abs(2*half/divisor-j*h)+arb("3e-30")
                gap = vmax([abs(state[i]-initial[i])-2*inflation-dt*speed
                            for i,speed in enumerate([40, 47, 81, 82])])
                gaps[str(divisor)] = {"node":j, "gap":gap.str(66)}
        if j == count:
            break
        state, sens, xround, mround = step(state, sens, h, order)
        xjump += xround+tail
        mjump += mround+norm*var_tail
        if (j+1)%500 == 0:
            print(sign, j+1, flush=True)
    assert digest(here / "frozen.json") == center_hash
    result = dict(sign=sign, n=count, order=order, dps=85, center=center_hash,
                  kernel=digest(source), own=digest(Path(__file__)),
                  initialRound=vmax([x.rad() for x in initial]).str(75),
                  xjump=xjump.str(75), mjump=mjump.str(75),
                  maxK=max_matrix.str(75), maxI=max_inverse.str(75),
                  maxState=[x.str(75) for x in max_state], primeChecks=gaps,
                  endpoint=[x.str(75) for x in state],
                  matrix=[[matrix[i,j].str(75) for j in range(6)] for i in range(6)])
    name = "plus.json" if sign == 1 else "minus.json"
    (here / name).write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("sign", type=int, choices=(-1, 1))
    evaluate(parser.parse_args().sign)
