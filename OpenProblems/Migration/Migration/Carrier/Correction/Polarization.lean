import Migration.Carrier.Correction.CorrectionData

/-! # Finite differences of the correction data without a segment integral -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Correction

section
namespace Site
variable (x : Site) (v : Step)

def Valid := 0 < 1+2*x.strain v

theorem metric_sq (a : x.Valid v) : (x.metric v)^2 = 1 + 2*x.strain v :=
  Real.sq_sqrt a.le

theorem metric_pos (a : x.Valid v) : 0<x.metric v := Real.sqrt_pos.mpr a

theorem cancel_root (a : x.Valid v) (b : 0<x.D) (d : x.D^2=1+2*x.b) (p : x.ε≠0) :
    (x.metric v - x.D)/x.ε = 2*v.B/(x.metric v + x.D) := by
  rw [div_eq_div_iff p (add_pos (x.metric_pos v a) b).ne',mul_comm (_ - _),←sq_sub_sq,x.metric_sq v a,d,strain]
  ring

/-- After dropping the slow square and the pulse terms, no inverse exponential remains. -/
def residual := 2*v.B/(x.metric v + x.D) * x.speedSq v +
  x.D*v.Yq*(x.slope v + (x.z+x.L)) - x.linear v

theorem regular_split (a : x.Valid v) (b : 0<x.D) (d : x.D^2=1+2*x.b) (p : x.ε≠0) :
    x.excess v = x.slow + x.originP + x.residual v := by
  rw [x.mass_split v p,x.cancel_root v a b d p,residual]

variable (u : Step)

/-- Exact polarization replaces differentiation along a segment of corrections. -/
def massB := (x.speedSq v + x.speedSq u) / (x.metric v + x.metric u) - x.M
def massY := (x.metric v + x.metric u)/2 * (x.slope v + x.slope u) - 2*x.d*x.c

theorem metric_diff (a : x.Valid v) (b : x.Valid u) :
    x.metric v - x.metric u = x.ε * (2*(v.B-u.B)/(x.metric v+x.metric u)) := by
  have h := add_pos (x.metric_pos v a) (x.metric_pos u b)
  rw [←mul_div_assoc,eq_div_iff h.ne',mul_comm (_ - _),←sq_sub_sq,x.metric_sq v a,x.metric_sq u b,strain,strain]
  ring

theorem slope_diff : x.slope v - x.slope u = x.ε*(v.Yq-u.Yq) := by unfold slope; ring

theorem speed_diff :
    x.speedSq v - x.speedSq u = x.ε*(v.Yq-u.Yq)*(x.slope v+x.slope u) := by
  rw [speedSq,speedSq,add_sub_add_left_eq_sub,sq_sub_sq,←x.slope_diff v u,mul_comm]

theorem mass_diff (a : x.Valid v) (b : x.Valid u) :
    x.mass v - x.mass u =
      x.ε * ((x.massB v u + x.M)*(v.B-u.B) + (x.massY v u + 2*x.d*x.c)*(v.Yq-u.Yq)) := by
  have g : x.mass v - x.mass u =
      ((x.metric v - x.metric u)*(x.speedSq v + x.speedSq u) +
        (x.metric v+x.metric u)*(x.speedSq v-x.speedSq u))/2 := by unfold mass; ring
  rw [g,x.metric_diff v u a b,x.speed_diff v u,massB,massY]
  ring

theorem excess_diff (a : x.Valid v) (b : x.Valid u) (p : x.ε≠0) :
    x.excess v - x.excess u = x.massB v u*(v.B-u.B) + x.massY v u*(v.Yq-u.Yq) := by
  have g := x.mass_diff v u a b
  rw [x.mass_identity v p,x.mass_identity u p,linear,linear] at g
  apply mul_left_cancel₀ p
  linarith only [g]

end Site

end

/-! ## Exact differences of all three data with explicit small coefficients -/

section
namespace Site
variable (x : Site) (v : Step)
variable (u : Step)

def displacement := x.slope v - x.d*x.c
def deficit := x.displacement v * (x.slope v + x.d*x.c) - (x.metric v - 1)*x.M

theorem deficit_eq : x.deficit v = x.speedSq v - x.metric v * x.M := by
  unfold deficit displacement speedSq M
  ring

theorem coeffB (a : x.Valid v) (b : x.Valid u) :
    x.massB v u = (x.deficit v + x.deficit u)/(x.metric v + x.metric u) := by
  have p := add_pos (x.metric_pos v a) (x.metric_pos u b)
  rw [massB,deficit_eq,deficit_eq,div_sub' p.ne']
  ring

theorem coeffY :
    x.massY v u = (x.metric v+x.metric u)/2*(x.displacement v+x.displacement u) +
      ((x.metric v-1)+(x.metric u-1))*x.d*x.c := by
  unfold massY displacement
  ring

theorem ratio_error (n : x.mass v≠0) :
    x.speedRatio v - 1 = -((x.metric v - 1)*x.M +
      x.metric v * x.displacement v * (x.slope v+x.d*x.c))/x.mass v := by
  rw [speedRatio,div_sub' n,mul_one]
  congr 1
  unfold mass M speedSq displacement
  ring

theorem ratio_diff (a : x.Valid v) (b : x.Valid u) (n : x.mass v≠0) (m : x.mass u≠0) :
    x.speedRatio v - x.speedRatio u = -x.ε * x.M/(x.mass v*x.mass u) *
      ((x.massB v u+x.M)*(v.B-u.B)+(x.massY v u+2*x.d*x.c)*(v.Yq-u.Yq)) := by
  rw [speedRatio,speedRatio,div_sub_div _ _ n m,div_mul_eq_mul_div]
  congr 1
  linear_combination -x.M * x.mass_diff v u a b

theorem flux_diff (p : x.ε≠0) :
    x.J v - x.J u = (x.speedRatio v-1)*(v.U-u.U) +
      x.flux u/x.ε * (x.speedRatio v-x.speedRatio u) := by
  unfold J flux
  field_simp
  ring

theorem height_diff :
    x.G v - x.G u = 2 * (
      (v.r-u.r)*x.c*x.displacement v - (v.B-u.B)*(x.bend v+x.d*x.s) -
        (v.A-u.A)*(x.height v-x.d*x.s)
      + x.quotient u*x.c*(v.Yq-u.Yq) - x.strain u*(v.Yqq-u.Yqq) -
        x.offset u*(v.Y-u.Y)) := by
  unfold G displacement slope bend height quotient strain offset
  ring

end Site

end

/-! ## Cancellation of the inverse exponential and the vanishing linearization error -/

section
namespace Site
variable (x : Site) (v : Step)
variable (u : Step)

theorem middle_diff (a : x.Valid v) (b : x.Valid u) (n : x.mass v≠0) (m : x.mass u≠0)
    (p : x.ε≠0) :
    x.J v - x.J u = (x.speedRatio v-1)*(v.U-u.U) -
      x.flux u * x.M/(x.mass v*x.mass u) *
        ((x.massB v u+x.M)*(v.B-u.B)+(x.massY v u+2*x.d*x.c)*(v.Yq-u.Yq)) := by
  rw [x.flux_diff v u p,x.ratio_diff v u a b n m]
  field_simp
  ring

theorem at_base (a : x.Valid v) (d : x.strain v=0) (e : x.slope v=x.d*x.c) :
    x.metric v = 1 ∧ x.mass v=x.M ∧ x.massB v v=0 ∧ x.massY v v=0 := by
  have z : x.metric v = 1 := by simp [metric,d]
  have u : x.displacement v = 0 := sub_eq_zero.mpr e
  refine ⟨z,?_,?_,?_⟩
  · simp only [mass,z,speedSq,e,M,one_mul,mul_pow]
  · rw [x.coeffB v v a a]
    simp [deficit,u,z]
  · rw [x.coeffY]
    simp [u,z]

end Site

end

end Correction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Correction.Site.regular_split
#print axioms MigrationGeometry.Carrier.Correction.Site.excess_diff
#print axioms MigrationGeometry.Carrier.Correction.Site.coeffB
#print axioms MigrationGeometry.Carrier.Correction.Site.coeffY
#print axioms MigrationGeometry.Carrier.Correction.Site.ratio_diff
#print axioms MigrationGeometry.Carrier.Correction.Site.flux_diff
#print axioms MigrationGeometry.Carrier.Correction.Site.height_diff
#print axioms MigrationGeometry.Carrier.Correction.Site.middle_diff
#print axioms MigrationGeometry.Carrier.Correction.Site.at_base
