import Migration.WavePole

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave.Plane.Inverse
namespace MigrationGeometry.Wave.Plane.Tip
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

def remCost := cost + factor
theorem remCost_pos : 0 < remCost := add_pos cost_pos factor_pos

variable {p : Base} {v : ℝ → ℂ} {K : ℝ}

theorem cosine_change (a : Axes p) {x y : ℝ} (e : End y) (h : |x-y| ≤ Real.pi/2) :
    |Real.cos x - Real.cos y| ≤ p.M x := by
  have c := Real.cos_nonneg_of_mem_Icc (abs_le.mp h)
  have u : |Real.sin x|^2 ≤ p.M x := by
    rw [normM]; exact pow_le_pow_left₀ (abs_nonneg _) (sin_bound a x) 2
  apply le_trans _ u
  rw [sq_abs, abs_le]
  have s := Real.sin_sq_add_cos_sq x
  have t := Real.abs_cos_le_one x
  rcases e with rfl|rfl
  · rw [sub_zero] at c
    rw [Real.cos_zero]
    constructor <;> nlinarith [(abs_le.mp t).2]
  · rw [Real.cos_sub_pi] at c
    rw [Real.cos_pi]
    constructor <;> nlinarith [(abs_le.mp t).1]

namespace Load
variable (l : Load p v K)
include l

theorem rem_local {x y : ℝ} (e : End y) (h : |x-y| ≤ Real.pi/2) :
    |residual p v x| ≤ remCost*K*p.M x := by
  have t : N p v y = -(tilt p v/2 * Real.cos y) := by
    rcases e with rfl|rfl
    · rw [zero_N,Real.cos_zero]; ring
    · rw [pi_N,Real.cos_pi]; ring
  have eq : residual p v x = N p v x - N p v y + tilt p v/2*(Real.cos x-Real.cos y) := by
    rw [residual,t]
    ring
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  apply (add_le_add (l.difference e h) (mul_le_mul l.tilt_bound (cosine_change l.toAxes e h)
    (abs_nonneg _) (mul_nonneg factor_pos.le l.nonneg))).trans
  exact le_of_eq (by unfold remCost; ring)

theorem regular_ratio (x : ℝ) : |remRatio p v x| ≤ remCost*K := by
  have per : Function.Periodic (remRatio p v) T := by
    intro t
    unfold remRatio residual
    rw [l.perN t,Inverse.mp p t]
    unfold T
    rw [Real.cos_add_two_pi]
  obtain ⟨z,⟨lo,hi⟩,eq⟩ := per.exists_mem_Ico pos x (-(Real.pi/2))
  unfold T at hi
  have e : ∃ y, End y ∧ |z-y| ≤ Real.pi/2 := by
    by_cases t : z ≤ Real.pi/2
    · exact ⟨0,Or.inl rfl,by rwa [sub_zero,abs_le,and_iff_right lo]⟩
    · exact ⟨Real.pi,Or.inr rfl,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  obtain ⟨y,en,near⟩ := e
  rw [eq,remRatio,abs_div,abs_of_pos (p.positive z),div_le_iff₀ (p.positive z)]
  exact l.rem_local en near
end Load

end MigrationGeometry.Wave.Plane.Tip
#print axioms MigrationGeometry.Wave.Plane.Tip.cosine_change
#print axioms MigrationGeometry.Wave.Plane.Tip.Load.regular_ratio
