import LengthGrowth.ActualFlow.ShortEndpoint

noncomputable section
namespace LengthGrowth.RotatingFront.Short
open Tail Matching

/-- Bounds on the true stable-plane boundary and on the unstable
correction along the two-dimensional family of terminal states. -/
structure Boundary where
  test : V4 →L[ℝ] V2
  norm : ‖test‖ ≤ 4
  close : ‖coarse-test‖ ≤ 1/1000

structure Correction where
  U : V2 → V4
  size : ∀ v, ‖v‖ ≤ shot → ‖U v‖ ≤ 35/10^10
  lip : ∀ v u, ‖v‖ ≤ shot → ‖u‖ ≤ shot → ‖U v-U u‖ ≤ 1/100 * ‖v-u‖

namespace Endpoint
variable (d : Endpoint) (b : Boundary) (g : Correction)

def psi (v : V2) : V2 := v - b.test (d.x v) + b.test (g.U v)

theorem expand (v : V2) :
    d.psi b g v = d.defect v - coarse d.x₀ - coarse (d.e v)
      + (coarse-b.test) (d.x v) + b.test (g.U v) := by
  simp only [psi,defect,sub_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply]
  unfold x
  simp only [map_add]
  abel

theorem psi_size {v : V2} (hv : ‖v‖ ≤ shot) :
    ‖d.psi b g v‖ ≤ shot := by
  rw [expand]
  have m := (d.defect.le_opNorm v).trans
    (mul_le_mul d.response hv (norm_nonneg _) (by norm_num))
  have a := (coarse.le_opNorm _).trans
    (mul_le_mul coarse_norm (d.size v hv) (norm_nonneg _) (by norm_num))
  have c := ((coarse-b.test).le_opNorm _).trans
    (mul_le_mul b.close (d.x_bound hv) (norm_nonneg _) (by norm_num))
  have t := (b.test.le_opNorm _).trans
    (mul_le_mul b.norm (g.size v hv) (norm_nonneg _) (by norm_num))
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add m d.residual)) a)) c)) t).trans
  norm_num [shot,last]

theorem contract {v u : V2} (hv : ‖v‖ ≤ shot) (hu : ‖u‖ ≤ shot) :
    ‖d.psi b g v - d.psi b g u‖ ≤ 1/5 * ‖v-u‖ := by
  rw [expand,expand,add_sub_add_comm,add_sub_add_comm,sub_sub_sub_comm,
    sub_sub_sub_cancel_right, ←map_sub, ←map_sub, ←map_sub, ←map_sub]
  have m := (d.defect.le_opNorm (v-u)).trans
    (mul_le_mul_of_nonneg_right d.response (norm_nonneg _))
  have a := (coarse.le_opNorm _).trans
    (mul_le_mul coarse_norm (d.lip v u hv hu) (norm_nonneg _) (by norm_num))
  have c := ((coarse-b.test).le_opNorm _).trans
    (mul_le_mul b.close (d.x_lip hv hu) (norm_nonneg _) (by norm_num))
  have t := (b.test.le_opNorm _).trans
    (mul_le_mul b.norm (g.lip v u hv hu) (norm_nonneg _) (by norm_num))
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add m a)) c)) t).trans
  linarith only [norm_nonneg (v-u)]

theorem match_square :
    ∃ v : V2, ‖v‖ ≤ shot ∧ b.test (d.x v - g.U v) = 0 := by
  obtain ⟨v,hv,h⟩ := ball_fixed shot_pos.le (d.psi b g) (fun _ hv => d.psi_size b g hv)
    (fun v u hv hu => (d.contract b g hv hu).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)))
  refine ⟨v,hv,?_⟩
  rw [map_sub]
  calc
    _ = v - d.psi b g v := by unfold psi; abel
    _ = 0 := sub_eq_zero.mpr h.symm

end Endpoint
end LengthGrowth.RotatingFront.Short
#print axioms LengthGrowth.RotatingFront.Short.Endpoint.contract
#print axioms LengthGrowth.RotatingFront.Short.Endpoint.match_square
