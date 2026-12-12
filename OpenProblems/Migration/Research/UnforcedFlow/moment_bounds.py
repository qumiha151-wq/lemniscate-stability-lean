"""Check moment witnesses using raw integer arithmetic and one 1001-term square."""

from pathlib import Path
from fractions import Fraction
import hashlib
import json
import re
import sys

here = Path(__file__).resolve().parent
J, M, D, B, N = 10, 3697, 2**57, 4096, 500


def rows(path):
    text = path.read_text("utf8")
    digest = hashlib.sha256(text.encode("utf8")).hexdigest()
    assert digest == "041234deda2a5111143225cea2a59c4543c91e28ac708861f75bec53ab96e8ba"
    data = {}
    for j, part in re.findall(r'rawSlice% (\d+) "([^"]+)"', text):
        t = int(j)
        for item in part.split():
            n, a, b = map(int, item.split(","))
            assert (t, n) not in data and 0 <= n <= M and 0 <= t <= J
            assert n or b == 0
            data[t, n] = a, b
    assert len(data) == 26598
    return data


def cost(a, b):
    """Twice the upper bound for the complex modulus."""
    return 2*(abs(a)+abs(b))-min(abs(a), abs(b))


def nearest(a):
    return (1 if a >= 0 else -1)*((abs(a)*B+D//2)//D)


def check(data):
    mass = [0]*5
    peak = [[0]*(J+1) for _ in range(5)]
    tail_v = tail_w = energy_w = 0
    center = {n: (0, 0) for n in range(-N, N+1)}
    for (j, n), (a, b) in data.items():
        for k in range(1, 5):
            c = cost(a, b)*n**k
            mass[k] += 2*c
            peak[k][j] = max(peak[k][j], c)
        vr, vi = -n*b, n*a
        if j == 0:
            energy_w += 2*(a*a+b*b)*n**4
        else:
            tail_w += 2*cost(a, b)*n**2
        if j == 0 and n <= N:
            x, y = nearest(vr), nearest(vi)
            center[n], center[-n] = (x, y), (x, -y)
            vr -= x*(D//B)
            vi -= y*(D//B)
        tail_v += 2*cost(vr, vi)
    square = {n: (0, 0) for n in range(-2*N, 2*N+1)}
    for n, (a, b) in center.items():
        for k, (x, y) in center.items():
            p, q = square[n+k]
            square[n+k] = p+a*x-b*y, q+a*y+b*x
    center_mass = sum(cost(*z) for z in center.values())
    center_peak = max(cost(*z) for z in center.values())
    square_mass = sum(cost(*z) for z in square.values())
    square_energy = sum(p*p+q*q for p, q in square.values())
    scalars = {
        "slope": (mass[1], 2*D, 965),
        "second": (mass[2], 2*D, 185000),
        "third": (mass[3], 2*D, 54000000),
        "fourth": (mass[4], 2*D, 19000000000),
        "slope_peak": (sum(peak[1]), 2*D, 15),
        "fourth_peak": (sum(peak[4]), 2*D, 110000000),
        "second_static_energy": (energy_w, D**2, 52000000),
        "second_tail": (tail_w, 2*D, 450),
        "slope_error_tenths": (10*tail_v, 2*D, 13),
        "center_mass": (center_mass, 2*B, 965),
        "center_peak": (center_peak, 2*B, 15),
        "center_square_mass": (square_mass, 2*B**2, 268000),
        "center_square_energy": (square_energy, B**4, 83000000),
    }
    for name, (num, den, cap) in scalars.items():
        assert num <= cap*den, name
    assert Fraction(17,16)*52000000+17*450**2 <= 61000000
    assert 268000+2*965*Fraction(13,10) <= 272000
    delta_energy = 4*965*15*Fraction(13,10)**2
    assert Fraction(25,24)*83000000+25*delta_energy <= 91000000
    return {name: list(row) for name, row in scalars.items()}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O. Assertions are required.")
    path = here.parents[1] / "Migration/FourierEarly000Angle.lean"
    if not path.exists():
        path = here.parents[2] / "outputs/open-problems/Migration/Migration/FourierEarly000Angle.lean"
    result = check(rows(path))
    summary = here / "moment_bounds.json"
    if sys.argv[1:] == ["--write"]:
        summary.write_bytes((json.dumps(result, indent=2)+"\n").encode("utf8"))
    else:
        assert result == json.loads(summary.read_bytes())
        print("All thirteen rational comparisons agree.")
