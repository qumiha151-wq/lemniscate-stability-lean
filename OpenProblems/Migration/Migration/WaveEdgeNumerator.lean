import Migration.WaveEdgeSolution
import Migration.WaveEdgeNear
import Migration.WaveEdgeSlope

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave.Plane.Inverse
namespace MigrationGeometry.Wave.Plane.Tip
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

def cost := slope*(Real.pi/2)
theorem cost_pos : 0 < cost := mul_pos slope_pos (by positivity)

namespace Load
variable {p : Base} {v : ℝ → ℂ} {K : ℝ}
variable (l : Load p v K)
include l

theorem difference {x y : ℝ} (e : End y) (h : |x-y| ≤ Real.pi/2) :
    |N p v x - N p v y| ≤ cost*K*p.M x := by
  have sk := mul_nonneg slope_pos.le l.nonneg
  let S := Icc (y-|x-y|) (y+|x-y|)
  have dmem (z : ℝ) : z ∈ S ↔ |z-y| ≤ |x-y| := by
    rw [abs_le]
    change _ ∧ _ ↔ _ ∧ _
    constructor <;> rintro ⟨i,j⟩ <;> constructor <;> linarith
  have dx : x ∈ S := (dmem x).mpr le_rfl
  have dy : y ∈ S := (dmem y).mpr (by rw [sub_self,abs_zero]; exact abs_nonneg _)
  have c : Convex ℝ S := convex_Icc _ _
  have b := c.norm_image_sub_le_of_norm_deriv_le
    (f := N p v) (C := slope*K*‖p.G x‖) (fun a _ => (l.dN a).differentiableAt)
    (fun a ha => by
      rw [(l.dN a).deriv,Real.norm_eq_abs]
      exact (l.DNbound a).trans (mul_le_mul_of_nonneg_left
        (near_speed l.toAxes e h ((dmem a).mp ha)) sk)) dy dx
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at b
  apply (b.trans (mul_le_mul_of_nonneg_left (distance_to_tip l.toAxes e h)
    (mul_nonneg sk (norm_nonneg _)))).trans
  rw [cost,normM]
  exact le_of_eq (by ring)

theorem local_N {x y : ℝ} (e : End y) (h : |x-y| ≤ Real.pi/2) :
    |N p v x| ≤ |tilt p v|/2 + cost*K*p.M x := by
  have t : |N p v y| = |tilt p v|/2 := by
    rcases e with rfl|rfl
    · rw [zero_N,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    · rw [pi_N,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have d := l.difference e h
  have f := abs_add_le (N p v x - N p v y) (N p v y)
  rw [sub_add_cancel,t] at f
  linarith only [d,f]

theorem bound_N (x : ℝ) : |N p v x| ≤ |tilt p v|/2 + cost*K*p.M x := by
  have per : Function.Periodic (fun t => |N p v t|-cost*K*p.M t) T := by
    intro t
    dsimp only
    rw [l.perN t,Inverse.mp p t]
  obtain ⟨z,⟨lo,hi⟩,eq⟩ := per.exists_mem_Ico pos x (-(Real.pi/2))
  unfold T at hi
  have e : ∃ y, End y ∧ |z-y| ≤ Real.pi/2 := by
    by_cases t : z ≤ Real.pi/2
    · exact ⟨0,Or.inl rfl,by rwa [sub_zero,abs_le,and_iff_right lo]⟩
    · exact ⟨Real.pi,Or.inr rfl,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  obtain ⟨y,en,near⟩ := e
  linarith only [eq,l.local_N en near]
end Load

end MigrationGeometry.Wave.Plane.Tip
#print axioms MigrationGeometry.Wave.Plane.Tip.Load.bound_N
