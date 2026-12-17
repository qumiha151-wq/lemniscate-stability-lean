import SolitonClassification.Contact.Observation

/-! Curvature derivatives and a differential identity of order eight. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace ClosedSimilarity.ShapeMoments.Contact
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section

namespace Explicit

/-- Curvature with its first three derivatives, the tangential component
of the similarity field and the dilation. All six entries are rescaled. -/
structure Data where
  k : ℝ
  v : ℝ
  r : ℝ
  j : ℝ
  u : ℝ
  a : ℝ

namespace Data

def jet (z : Data) : ℕ → ℝ
  | 0 => z.k
  | 1 => z.v
  | 2 => z.r
  | 3 => z.j
  | 4 => z.k*z.a + z.v*z.u - 1/2*z.k^5 - 3*z.k*z.v^2 - 5/2*z.k^2*z.r
  | 5 => 2*z.v*z.a + z.r*z.u - 12*z.k*z.v*z.r - 3*z.k^4*z.v - 3*z.v^3 - 5/2*z.k^2*z.j
  | 6 => 3*z.r*z.a + z.j*z.u - 13*z.k*z.r^2 + 11/4*z.k^4*z.r - 21*z.v^2*z.r
        - 17*z.k*z.v*z.j - 9/2*z.k^3*z.v^2 - 5/2*z.k^3*z.a - 5/2*z.k^2*z.v*z.u + 5/4*z.k^7
  | 7 => 4*z.j*z.a + z.k*z.u*z.a + z.v*z.u^2 - 1/2*z.k^5*z.u - 25*z.k*z.v^2*z.u
        - 5*z.k^2*z.r*z.u - 44*z.k*z.r*z.j + 9/4*z.k^4*z.j - 55*z.v*z.r^2
        + 47*z.k^3*z.v*z.r - 38*z.v^2*z.j - 27*z.k^2*z.v*z.a + 37/2*z.k^6*z.v
        + 75/2*z.k^2*z.v^3
  | 8 => 5*z.k*z.a^2 + 7*z.v*z.u*z.a - 3/4*z.k^5*z.a - 129*z.k*z.v^2*z.a - 87*z.k^2*z.r*z.a
        + z.r*z.u^2 - 106*z.k*z.v*z.r*z.u - 5/4*z.k^4*z.v*z.u + 303/8*z.k^6*z.r
        - 7/8*z.k^9 - 63*z.v^3*z.u + 1011/2*z.k^2*z.v^2*z.r + 543/4*z.k^5*z.v^2
        - 5*z.k^2*z.j*z.u + 162*z.k^3*z.r^2 - 230*z.v*z.r*z.j - 44*z.k*z.j^2
        + 56*z.k^3*z.v*z.j - 55*z.r^3 + 189*z.k*z.v^4
  | 9 => 12*z.v*z.a^2 + 9*z.r*z.u*z.a - 775*z.k*z.v*z.r*z.a + 95/2*z.k^4*z.v*z.a
        - 192*z.v^3*z.a - 180*z.k^2*z.j*z.a + z.j*z.u^2 - 108*z.k*z.r^2*z.u
        + 41/4*z.k^4*z.r*z.u - 525*z.v^2*z.r*z.u - 204*z.k*z.v*z.j*z.u
        + 2178*z.k^2*z.v*z.r^2 + 528*z.k^5*z.v*z.r + 66*z.k^3*z.v^2*z.u - 141/4*z.k^8*z.v
        + 675/8*z.k^6*z.j + 2520*z.k*z.v^3*z.r + 2169/4*z.k^4*z.v^3
        + 1875/2*z.k^2*z.v^2*z.j - 5*z.k^3*z.u*z.a - 5*z.k^2*z.v*z.u^2 + 5/2*z.k^7*z.u
        + 605*z.k^3*z.r*z.j - 395*z.r^2*z.j - 274*z.v*z.j^2 + 189*z.v^5
  | _ => 0

/-- The seven coefficients of a differential identity. -/
def weight (z : Data) : ℕ → ℝ
  | 0 => -(9/5*z.k*z.j*z.u) - 3*z.k^3*z.v*z.u - 183/2*z.j^2 + 73/5*z.k*z.r*z.a
        + 354/5*z.v^4 - 401/5*z.v^2*z.a - 439/40*z.v*z.r*z.u - 8943/40*z.k^2*z.r^2
        + 5*z.k^4*z.a - 10*z.a^2
  | 1 => -(167*z.v^2*z.u) - 2229/20*z.k*z.v*z.a + 5907/40*z.k*z.v^3 - 6041/80*z.k^3*z.j
        + 6*z.k^4*z.u - 8*z.u*z.a + 1141/40*z.k^5*z.v + 1519/80*z.k^2*z.v*z.r
        - 149/40*z.k*z.r*z.u - 230*z.r*z.j
  | 2 => -(2351/40*z.k^2*z.a) - 2591/10*z.k^2*z.v^2 + 8073/80*z.k^3*z.r - 203/4*z.k*z.v*z.u
        - 165*z.r^2 + 2047/80*z.k^6 - 365/2*z.v*z.j - z.u^2
  | 3 => -(9769/80*z.k^3*z.v) + 22/5*z.k^2*z.u - 609/8*z.k*z.j - 2125/8*z.v*z.r
  | 4 => -(3131/40*z.k*z.r) + 11*z.a - 197/5*z.v^2 - 49/4*z.k^4
  | 5 => -(1653/40*z.k*z.v) + 2*z.u
  | 6 => -(22/5*z.k^2)
  | _ => 0

def linear (z : Data) (x : ℕ → ℝ) :=
  z.weight 0*x 0 + z.weight 1*x 1 + z.weight 2*x 2 + z.weight 3*x 3 +
    z.weight 4*x 4 + z.weight 5*x 5 + z.weight 6*x 6

def response (z : Data) (H α : ℝ) (i : ℕ) :=
  z.jet (i+1)*H+((i:ℝ)+1)*z.jet i*α

end Data

end Explicit

end

section

namespace Explicit

namespace Data
set_option maxHeartbeats 2600000

/-- Both unknown coefficients H and α are eliminated by the same row.
This polynomial identity holds without a nonvanishing assumption on any jet. -/
theorem relation (z : Data) (H α : ℝ) :
    z.response H α 8 = z.linear (z.response H α) := by
  norm_num [linear,response,jet,weight]
  ring

end Data

end Explicit

end

section

namespace Explicit

/-- One instantaneous arclength change with speed c. -/
structure Evolves (z : ℝ → Data) (t c : ℝ) : Prop where
  dk : HasDerivAt (fun s => (z s).k) (c*(z t).v) t
  dv : HasDerivAt (fun s => (z s).v) (c*(z t).r) t
  dr : HasDerivAt (fun s => (z s).r) (c*(z t).j) t
  dj : HasDerivAt (fun s => (z s).j) (c*(z t).jet 4) t
  du : HasDerivAt (fun s => (z s).u)
    (c*((z t).a-(z t).k*(z t).r-(z t).k^4/2)) t
  da : HasDerivAt (fun s => (z s).a) 0 t

variable {t c : ℝ} {z : ℝ → Data}

theorem power_derivative {f : ℝ → ℝ} {u : ℝ} {m : ℕ} (h : HasDerivAt f u t) :
    HasDerivAt (fun r => f r^m) (↑m*f t^(m-1)*u) t := h.pow m

set_option maxHeartbeats 3500000

theorem Evolves.jets (e : Evolves z t c) (i : ℕ) (p : i<9) :
    HasDerivAt (fun s => (z s).jet i) (c*(z t).jet (i+1)) t := by
  have hk := e.dk
  have hv := e.dv
  have hr := e.dr
  have hj := e.dj
  have hu := e.du
  have ha := e.da
  interval_cases i
  · exact hk
  · exact hv
  · exact hr
  · exact hj
  all_goals
    simp only [Data.jet]
    apply HasDerivAt.congr_deriv
    · repeat' first
        | exact hk | exact hv | exact hr | exact hj | exact hu | exact ha
        | exact hasDerivAt_const t _
        | apply HasDerivAt.fun_sub
        | apply HasDerivAt.fun_add
        | apply power_derivative
        | apply HasDerivAt.fun_mul
    · try simp only [Data.jet]
      ring

end Explicit

end

end ClosedSimilarity.ShapeMoments.Contact
