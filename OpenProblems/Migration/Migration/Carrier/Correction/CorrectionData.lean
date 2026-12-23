import Migration.Carrier.Correction.TerminalTarget

/-! # Exact identities (4.15)-(4.17) without division by the sine of a turn angle for the correction -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Correction

section


/-- Values at one time and angle. The pulse, heat slopes and residuals are fixed. -/
structure Site where
  s : ℝ
  c : ℝ
  d : ℝ
  last : ℝ
  ε : ℝ
  y : ℝ
  z : ℝ
  zq : ℝ
  b : ℝ
  D : ℝ
  V : ℝ
  I : ℝ
  E : ℝ
  P : ℝ
  w : ℝ
  L : ℝ
  Lq : ℝ
  Z : ℝ

/-- The quotient r is a separate continuous field, including at the turns. -/
structure Step where
  Y : ℝ
  Yq : ℝ
  Yqq : ℝ
  B : ℝ
  A : ℝ
  r : ℝ
  U : ℝ

namespace Site
variable (x : Site) (v : Step)

def M := x.s^2 + x.d^2 * x.c^2
def height := x.y + x.w + x.ε * v.Y
def slope := x.z + x.L + x.ε * v.Yq
def bend := x.zq + x.Lq + x.ε * v.Yqq
def strain := x.b + x.ε * v.B
def offset := x.ε * v.A
def quotient := x.b / x.s + x.ε * v.r
def flux := x.I + x.ε * v.U
def metric := Real.sqrt (1 + 2*x.strain v)
def speedSq := x.s^2 + (x.slope v)^2
def mass := x.metric v * x.speedSq v
def premass := x.D * (x.s^2 + x.z^2)

def originG := (-x.E + 2*(x.b/x.s)*x.c*x.L - 2*x.b*x.Lq) / x.ε

/-- Formula (4.15) uses the continuous unknown r in place of the singular quotient. -/
def G := x.originG + 2 * (
    v.r*x.c*(x.z+x.L-x.d*x.c) - v.B*(x.zq+x.Lq+x.d*x.s) - v.A*(x.y+x.w-x.d*x.s)
    + (x.b/x.s)*x.c*v.Yq - x.b*v.Yqq
    + x.ε*(v.r*x.c*v.Yq - v.B*v.Yqq - v.A*v.Y))

def rhs := 2*x.quotient v*x.c*x.slope v - 2*x.strain v*x.bend v - 2*x.offset v*x.height v

theorem balance (a : v.B-v.A=x.s*v.r) (b : x.b=x.s*(x.b/x.s)) :
    x.strain v - x.offset v = x.s * x.quotient v := by
  unfold strain offset quotient
  linear_combination x.ε * a + b

theorem height_identity (unit : x.s^2+x.c^2=1) (p : x.ε≠0) (a : v.B-v.A=x.s*v.r) :
    x.E + 2*(x.b/x.s)*x.c*x.z - 2*x.b*x.zq + x.ε*(2*x.d*v.r+x.G v) = x.rhs v := by
  unfold G originG rhs quotient slope strain bend offset height
  rw [mul_add x.ε,mul_add x.ε,mul_div_cancel₀ _ p]
  linear_combination -2*x.ε*x.d*x.s*a - 2*x.ε*x.d*v.r*unit

theorem height_iff (unit : x.s^2+x.c^2=1) (p : x.ε≠0) (a : v.B-v.A=x.s*v.r) (T : ℝ) :
    x.E + 2*(x.b/x.s)*x.c*x.z - 2*x.b*x.zq + x.ε*T = x.rhs v ↔
      T-2*x.d*v.r=x.G v := by
  rw [←x.height_identity v unit p a,add_right_inj,mul_right_inj' p,sub_eq_iff_eq_add']

end Site

end

/-! ## Flux and mass identities, including the slow square and the stationary harmonic -/

section
namespace Site
variable (x : Site) (v : Step)

def speedRatio := x.M / x.mass v

/-- The pulse flux vanishes on a neighbourhood of every zero of premass. -/
def J := (x.speedRatio v - 1) * v.U + x.I / x.ε * (x.speedRatio v - x.M/x.premass)

theorem middle_identity (n : x.M≠0) (p : x.ε≠0) :
    x.s^2/x.premass*x.I + x.ε * (x.s^2/x.M * (v.U+x.J v)) =
    x.s^2/x.mass v * x.flux v := by
  unfold J speedRatio flux
  simp only [div_eq_mul_inv]
  field_simp
  ring

theorem middle (n : x.M≠0) (p : x.ε≠0) (F : ℝ)
    (a : F = x.s^2/x.M * (v.U+x.J v)) :
    x.s^2/x.premass*x.I + x.ε*F = x.s^2/x.mass v * x.flux v := by
  rw [a,x.middle_identity v n p]

def linear := x.M*v.B + 2*x.d*x.c*v.Yq

/-- The excess over the pulse and the stationary harmonic, in shifted variables. -/
def excess := (x.mass v - x.premass - x.last^2*x.c^2 - x.P)/x.ε - x.linear v

def slow := (x.Z^2 - x.last^2*x.c^2)/x.ε

def originP := (2*x.D*x.z*x.L + (x.D-1)*x.L^2 + 2*x.Z*(x.L-x.Z) +
  (x.L-x.Z)^2 - x.P) / x.ε

theorem mass_identity (p : x.ε≠0) :
    x.mass v = x.premass + x.P + x.last^2*x.c^2 + x.ε*(x.linear v + x.excess v) := by
  rw [excess,add_sub_cancel,mul_div_cancel₀ _ p]
  ring

theorem mass_split (p : x.ε≠0) :
    x.excess v = x.slow + x.originP +
      ((x.metric v - x.D)/x.ε * x.speedSq v +
        x.D*v.Yq*(x.slope v + (x.z+x.L)) - x.linear v) := by
  unfold excess slow originP mass premass speedSq slope
  field_simp
  ring

end Site

end

end Correction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Correction.Site.height_iff
#print axioms MigrationGeometry.Carrier.Correction.Site.middle_identity
#print axioms MigrationGeometry.Carrier.Correction.Site.mass_identity
#print axioms MigrationGeometry.Carrier.Correction.Site.mass_split
