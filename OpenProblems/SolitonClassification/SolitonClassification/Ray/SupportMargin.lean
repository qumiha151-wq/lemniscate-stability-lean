import SolitonClassification.Ray.RadialFaces

/-! # Stability of the angle sign under short-time support variation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Shot

variable (x : Shot)

theorem support_face {T M b σ : ℝ} (one : σ^2 = 1) (b0 : 0 < b) (p : 0 < T) (r : T ≤ M)
    (f : σ*x.F 0 = b) (h : ∀ s ∈ Icc 0 M, |x.k s| ≤ 1/2)
    (a : ∀ s ∈ Icc 0 T, |x.F s - x.F 0| ≤ b/4 ∧ |x.k s|^3 ≤ b/2)
    (small : x.k M*x.v M < b^2*T^3/48) :
    σ*x.θ M < -(b*T^3/96) := by
  have hs : |σ| = 1 := by
    rw [← Real.sqrt_sq_eq_abs,one,Real.sqrt_one]
  have i (s) (t : s ∈ Icc 0 T) : |σ*x.bend s - b| ≤ b/2 := by
    rw [← f,← mul_sub,abs_mul,hs,one_mul,f,bend,sub_right_comm]
    apply (abs_sub _ _).trans
    rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [(a s t).1,(a s t).2]
  have y := x.angle_face (d := b/2) (H := 2*b) one (by positivity) p r h
    (fun s t => by linarith only [(abs_le.mp (i s t)).1])
    (by linarith only [b0,(abs_le.mp (i 0 ⟨le_rfl,p.le⟩)).2]) (by linarith only [small])
  convert y using 1
  field_simp
  ring

end Shot

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Shot.support_face
