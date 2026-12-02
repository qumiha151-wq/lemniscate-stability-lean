"""Extract exact polar-angle bounds from the kernel-checked sixfold step boxes."""
from fractions import Fraction
from pathlib import Path
import re

def arctan_inv_bounds(n):
    terms = [Fraction((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(12)]
    return sum(terms), sum(terms[:-1])

def verify(project):
    boxes = {}
    for source in project.glob("SixfoldBroadB*.lean"):
        for line in source.read_text("utf8").splitlines():
            m = re.fullmatch(r"def b(\d+) : Box := ⟨#\[(.*)\],rfl⟩", line)
            if not m:
                continue
            pairs = re.findall(r"⟨(-?\d+),(\d+)⟩", m[2])
            assert len(pairs) == 6
            row = [(Fraction(int(c)-int(r),10**28),Fraction(int(c)+int(r),10**28)) for c,r in pairs]
            idx = int(m[1])
            assert idx not in boxes or boxes[idx] == row
            boxes[idx] = row
    assert set(boxes) == set(range(337))
    h = Fraction(100706710948376161,13440000000000000000)
    # Speeds bound the change between each time and the nearer node.
    for start, stop, component, speed, lo, hi in [
            (0,40,0,36,2,3), (0,40,2,75,Fraction(-31,10),Fraction(-18,10)),
            (40,304,3,75,-3,Fraction(-1,4)),
            (304,336,0,36,Fraction(-5,2),Fraction(-18,10)),
            (304,336,2,75,-1,Fraction(-1,5))]:
        for i in range(start,stop+1):
            a,b = boxes[i][component]
            assert lo <= a-speed*h/2 and b+speed*h/2 <= hi
    assert boxes[125][2][1] < 0 < boxes[126][2][0]
    assert boxes[256][2][1] < 0 < boxes[255][2][0]
    assert min(boxes[i][0][0]-36*h/2 for i in (125,126)) > 0
    assert max(boxes[i][0][1]+36*h/2 for i in (255,256)) < 0
    a5,b5=arctan_inv_bounds(5)
    a239,b239=arctan_inv_bounds(239)
    pi_lo,pi_hi=16*a5-4*b239,16*b5-4*a239
    upper_turn=(boxes[125][5][0]-pi_hi/2,boxes[126][5][1]-pi_lo/2)
    lower_turn=(boxes[256][5][0]-pi_hi/2,boxes[255][5][1]-pi_lo/2)
    assert Fraction(2041,10000) < upper_turn[0] <= upper_turn[1] < Fraction(2120,10000)
    assert Fraction(885,10000) < lower_turn[0] <= lower_turn[1] < Fraction(987,10000)
    coeff=(Fraction(1,6)+2*(upper_turn[0]-lower_turn[1])/pi_hi,
           Fraction(1,6)+2*(upper_turn[1]-lower_turn[0])/pi_lo)
    assert Fraction(233,1000) < coeff[0] <= coeff[1] < Fraction(246,1000)
    print("336 steps; 0.2041 < A < 0.2120; 0.0885 < B < 0.0987; 0.233 < C < 0.246")

if __name__ == "__main__":
    import sys
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[2]/"SolitonClassification")
