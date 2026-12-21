import Migration.Carrier.GlobalMultiplier

/-! # Global divergence inequality with an integrable error linear in the smoothing parameter -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Slice
variable (A : Slice) {f g : ℝ → ℝ} {s t x y : ℝ}

def bound := A.energy * A.len / (8 * A.margin)
def cost (s : ℝ) := A.k s^2 + |A.p s * A.ψ₁ s|
def rate (ε s : ℝ) := signD ε (A.k s) * A.p s * A.current s +
  sign ε (A.k s) * (A.k s ^3 + 2*A.ψ s*A.force s)

theorem rate_d {ε : ℝ} (e : 0 < ε) (s : ℝ) :
    HasDerivAt (fun r => sign ε (A.k r) * A.current r) (A.σ s * A.rate ε s) s := by
  apply (((SmoothSign.d e _).comp s (A.dk s)).mul (A.current_d s)).congr_deriv
  simp only [Function.comp_apply,rate]
  ring

theorem rate_cont {ε : ℝ} (e : 0 < ε) : Continuous (A.rate ε) := by
  have a : Continuous (fun s => sign ε (A.k s)) :=
    continuous_iff_continuousAt.mpr fun s =>
      ((SmoothSign.d e _).comp s (A.dk s)).continuousAt
  have b : Continuous (fun s => signD ε (A.k s)) :=
    continuous_const.div (((A.ck.pow 2).add continuous_const).sqrt.pow 3)
      fun s => pow_ne_zero _ (SmoothSign.pos e _).ne'
  exact ((b.mul A.cp).mul A.current_cont).add
    (a.mul ((A.ck.pow 3).add ((continuous_const.mul A.cψ).mul A.cf)))

theorem rate_zero {ε : ℝ} (e : 0 < ε) : A.total (A.rate ε) = 0 :=
  A.total_d (fun s => by simp only [A.pk s,A.current_period s]) (A.rate_cont e) (A.rate_d e)

theorem cost_cont : Continuous A.cost := (A.ck.pow 2).add (A.cp.mul A.cψ₁).abs

theorem signed_estimate {ε : ℝ} (e : 0 < ε) (h : A.span < π) (s : ℝ) :
    |A.k s| ^3 ≤ A.rate ε s + (A.bound * |A.force s| + ε * A.cost s) := by
  have i := A.ψ_nonneg h s
  have d := SmoothSign.nonneg e (A.k s)
  have a := mul_nonneg (mul_nonneg d i) (sq_nonneg (A.p s))
  have b := (mul_le_mul_of_nonneg_left (le_abs_self (A.p s * A.ψ₁ s))
    (mul_nonneg d (sq_nonneg (A.k s)))).trans
    (mul_le_mul_of_nonneg_right (SmoothSign.small e (A.k s)) (abs_nonneg _))
  have c : -(sign ε (A.k s) * A.force s) ≤ |A.force s| := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (SmoothSign.bounded e _)
  have z := mul_le_mul_of_nonneg_left c i
  have v := mul_le_mul_of_nonneg_right (A.ψ_bound h s) (abs_nonneg (A.force s))
  unfold rate current bound cost
  linarith [SmoothSign.cube e (A.k s)]

end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Slice.rate_zero
#print axioms MigrationGeometry.Carrier.Slice.signed_estimate
