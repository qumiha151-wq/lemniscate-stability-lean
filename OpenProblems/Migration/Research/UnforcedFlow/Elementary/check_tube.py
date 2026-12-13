"""Rational downstream check on all 454 half-slabs, Python standard library only."""
from base64 import b64decode
from fractions import Fraction as Q
from hashlib import sha256
from io import BytesIO
import json
from math import isqrt
from pathlib import Path
from zipfile import ZipFile

if not __debug__:
    raise RuntimeError("Please enable Python assertions.")

FILES = {
    "correct_early_source_integer": "154b7490036ac4f649395f20eb51247838236ab02081b7c5384cf85f285a478f",
    "correct_early_geometry": "794e3aa94e1eb332bfd9e3aba8c8faccb1e33b2c9dc98bfcffc07e1572ad695a",
    "curvature_caps": "5a030e22d879465f7bfd4164f3d4f14451923b0dca0197ee829e9ad46fbc90f5",
    "jacobi_smoothing": "b9ebb53a92b83d6859f05240c60ef8bbd458735784bac0b82a1123b3ffbb12bf",
    "riccati_certified": "54d45a016b5f1dda59e197d04fabb3b8b37211f4c9e424e0eef0cef9bd2a87f4",
    "cheb_adapt": "1faeef9783f7c08485c2e8eb2ee37680acde0abf5c4b6bb90dda7af946fe65e6",
    "radau_tight": "3a8fc587da3e6562291cfc8b723337be4a7d50ea564e2053b2b48f5faa5626aa",
}

def load():
    raw = b64decode(Path(__file__).with_name("seven.zip.b64").read_bytes())
    data = []
    with ZipFile(BytesIO(raw)) as z:
        for name, digest in FILES.items():
            b = z.read(name + ".json")
            assert sha256(b).hexdigest() == digest
            data.append(json.loads(b, parse_float=Q))
    return data

scale = 1 << 160
guard = Q(1000001, 1000000)
small = Q(1, 10**10)

def ceil(x):
    return -((-x.numerator) // x.denominator)

def up(x):
    assert x >= 0
    return Q(ceil(x * scale), scale)

def root(x, n=2):
    assert x >= 0 and n in (2, 8)
    y = ceil(x * scale**n)
    k = isqrt(y) if n == 2 else isqrt(isqrt(isqrt(y)))
    k += (k**n < y)
    assert k**n >= y
    return Q(k, scale)

def exp_upper(x):
    assert 0 <= x < 1
    y = up(1 / (1 - x / 2**24))
    for _ in range(24):
        y = up(y*y)
    return y

def decimal(x, upper=True, digits=18):
    sign = 1 if upper else -1
    a,b = divmod(sign * ceil(sign * x * 10**digits), 10**digits)
    return str(a) + "." + str(b).zfill(digits)

def check():
    src, geo, caps, heat, roots, mesh, rad = load()
    assert geo["source_certificate_sha256"] == FILES["correct_early_source_integer"]
    assert caps["complete"] and roots["complete"]
    assert len(geo["rows"]) == len(caps["rows"]) == len(heat["rows"]) == 454
    assert len(src["rows"]) == len(roots["rows"]) == len(rad["rows"]) == 227
    assert geo["initial_angular_root_difference"] * guard < Q(31, 10**34)
    mass, path = Q(8*31, 10**34), Q(0)
    times, factors, recent, ratios = [Q(0)], [], [], []
    for k in range(454):
        i,j = divmod(k, 2)
        b, p, t = (v["rows"][i] for v in (src, roots, rad))
        assert b["i"] == p["i"] == t["i"] == i
        assert len(b["sub"]) == len(t["sub"]) == 2
        s, sub = b["sub"][j], t["sub"][j]
        assert Q(*sub["begin"]) == Q(j, 2) and Q(*sub["end"]) == Q(j+1, 2)
        g, c, m = (v["rows"][k] for v in (geo, caps, heat))
        assert all((v["i"], v["j"]) == (i,j) for v in (g,c,m))
        r = Q(p["root_num"], p["root_den"])
        h = Q(mesh["knots"][i+1] - mesh["knots"][i], 2*mesh["time_scale"])
        assert 0 < h <= g["h"] <= h * guard
        assert 4 < r == c["root"] == m["root"] < 263
        assert 0 < s["K"] <= 7328 and s["p"] == g["raw_degree"] == 16
        assert max(g["normalized_curvature_difference"]) * guard < small
        past = m["past"]
        assert 0 <= past <= k
        assert past == 0 or Q(99,100)*(times[k]-times[past])*r**4 > Q(1001,10**6)
        times.append(times[k] + h)

        # One RMS bound, one time supremum. No band estimates.
        A = guard * s["angular_rms"]
        lo, hi = g["rho_low"]/guard, g["rho_high"]*guard
        assert 0 < lo < hi and A > 0
        mass += hi*A
        G = up(mass/lo)
        assert G < Q(1, 10**9)
        v,w,jj = [(guard*x + small)*r**n for n,x in enumerate(c["reference"],1)]
        fourth = s["K"]*(2*s["K"]+1)*jj
        eps = up(small + G * max((7*v + 13*w)/r, (9*w + 6*v*v + 13*jj)/r**2,
                                  (11*jj + 18*v*w + 8*v**3 + 13*fourth)/r**3))
        assert eps < Q(1, 10**7)
        primitive = 16*(w*w + v**4/2)
        close = h*G*(7*jj + 16*v*w + 12*v**3 + Q(102,100)*(primitive + v*w))
        weight = hi*root(hi*(1+G))
        avg, peak = up(weight*(A+close)), up(weight*(195*A+close))

        # The propagated physical norm, then four short-time smoothing bounds.
        factors.append(exp_upper(Q(1005,1000)*h*r**4))
        path = up(factors[k]*(path+avg))
        inv = guard*Q(1002,1000)/min(v["rho_low"] for v in geo["rows"][past:k+1])
        inv = up(max(inv, guard*m["rho_inverse_upper"]))
        rt = root(inv)
        l2 = up(rt*path)
        assert 0 < m["scaled_window"] <= Q(1,1000)
        far = root(guard*r**4/m["scaled_window"], 8)
        near = root(Q(100,99)/h, 8)
        recent.append([up(peak*near**z*Q(8,8-z)) for z in (1,3,5,7)])
        extra, gain = [Q(0)]*4, Q(1)
        for f in range(k, past-1, -1):
            gain = up(gain*factors[f])
            for n in range(4):
                extra[n] += gain*recent[f][n]
        P = [up(guard*m["C"][n]*(far**(2*n+1)*l2 + rt*extra[n])) for n in range(4)]

        # Pointwise curvature caps on the trial and the corrected reference.
        V,W = guard*c["V"], guard*c["W"]
        ell = up(inv*V*r*l2)
        wr,jr = [guard*q + eps for q in c["reference"][1:]]
        phase = Q(88,7)*r*ell
        dx = up(eps + V*ell + inv*(P[2] + (V*r)**2*P[0])/r + wr*phase)
        dy = up(eps + 2*W*ell + inv*(P[3] + 3*V*W*r**3*P[0] + (V*r)**2*P[1])/r**2 + jr*phase)
        x,y = c["curvature_box"]
        ratios.append((dx/x, dy/y, 1000*ell, G, eps))
        assert 0 < x and 0 < y and max(ratios[-1]) < 1

    # The two endpoint inputs are the independent integer enclosures.
    initial = Q(221511600508519392, 10**18)
    terminal = Q(232167860969107647, 10**18) - P[0]
    line = Q(9,40)
    assert initial < line < terminal and terminal-initial > Q(1065,10**5)
    return {"count":len(ratios), "maxima_curvature_gradient_loglength_G_eps":
            [decimal(max(col), digits=26) for col in zip(*ratios)],
            "position_error_upper":decimal(P[0]), "terminal_min_lower":decimal(terminal,False),
            "separation_lower":decimal(terminal-initial,False),
            "initial_clearance_lower":decimal(line-initial,False),
            "terminal_clearance_lower":decimal(terminal-line,False)}

if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
