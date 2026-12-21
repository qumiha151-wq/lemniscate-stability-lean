import Migration.Carrier.SmoothSign

/-! # One angular multiplier works simultaneously on all curvature components -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Slice
variable (A : Slice) {f g : ℝ → ℝ} {s t x y : ℝ}

def ψ (s : ℝ) := cos (A.shifted s) / A.margin - 1
def ψ₁ (s : ℝ) := -sin (A.shifted s) / A.margin
def current (s : ℝ) := 2 * A.ψ s * A.p s - A.ψ₁ s * A.k s ^2

theorem ψ_nonneg (h : A.span < π) (s : ℝ) : 0 ≤ A.ψ s :=
  sub_nonneg.mpr ((one_le_div (A.margin_pos h)).mpr (A.cos_lower h.le s))

theorem ψ_bound (h : A.span < π) (s : ℝ) :
    2 * A.ψ s ≤ A.energy * A.len / (8 * A.margin) := by
  have p := A.margin_pos h
  rw [ψ]
  field_simp
  linarith [A.sag,cos_le_one (A.shifted s),A.span_square]

theorem ψ_d (s : ℝ) : HasDerivAt A.ψ (A.ψ₁ s * (A.σ s * A.k s)) s := by
  apply (((A.shifted_d s).cos.div_const A.margin).sub_const 1).congr_deriv
  unfold ψ₁; ring

theorem ψ₁_d (s : ℝ) :
    HasDerivAt A.ψ₁ (-(A.ψ s+1) * (A.σ s * A.k s)) s := by
  apply ((A.shifted_d s).sin.neg.div_const A.margin).congr_deriv
  unfold ψ; ring

theorem current_d (s : ℝ) :
    HasDerivAt A.current (A.σ s * (A.k s ^3 + 2*A.ψ s*A.force s)) s := by
  apply ((((A.ψ_d s).const_mul 2).mul (A.dp s)).sub
    ((A.ψ₁_d s).mul ((A.dk s).pow 2))).congr_deriv
  simp only [Nat.cast_ofNat,Pi.pow_apply]
  ring

theorem current_period : Function.Periodic A.current (2*π) := fun s => by
  simp only [current,ψ,ψ₁,A.pk s,A.pp s,A.shifted_period s]

theorem cψ : Continuous A.ψ :=
  continuous_iff_continuousAt.mpr fun s => (A.ψ_d s).continuousAt

theorem cψ₁ : Continuous A.ψ₁ :=
  continuous_iff_continuousAt.mpr fun s => (A.ψ₁_d s).continuousAt

theorem current_cont : Continuous A.current :=
  continuous_iff_continuousAt.mpr fun s => (A.current_d s).continuousAt

end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Slice.current_d
#print axioms MigrationGeometry.Carrier.Slice.ψ_bound
