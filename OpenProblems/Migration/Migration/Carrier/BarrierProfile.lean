import Migration.Carrier.PeriodicVariation

/-! # The continuous and strictly increasing energy threshold for the width -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

def weight (s : ℝ) := √(cos s)
def distance (s : ℝ) := prim weight (s/2) - prim weight (-s/2)
def barrier (s : ℝ) := 2 * distance s ^2

theorem weight_cont : Continuous weight := Real.continuous_cos.sqrt
theorem distance_cont : Continuous distance :=
  ((prim_cont weight_cont).comp (continuous_id.div_const _)).sub
    ((prim_cont weight_cont).comp (continuous_id.neg.div_const _))
theorem barrier_cont : Continuous barrier := continuous_const.mul (distance_cont.pow 2)
@[simp] theorem distance_zero : distance 0 = 0 := by simp [distance]
@[simp] theorem barrier_zero : barrier 0 = 0 := by simp [barrier]

theorem weighted_mono : Monotone (prim weight) :=
  monotone_of_deriv_nonneg (fun s => (prim_d weight_cont s).differentiableAt)
    (fun s => by rw [(prim_d weight_cont s).deriv]; exact Real.sqrt_nonneg _)

theorem distance_nn {s : ℝ} (h : 0 ≤ s) : 0 ≤ distance s :=
  sub_nonneg.mpr (weighted_mono (by linarith))

theorem distance_strict : StrictMonoOn distance (Icc 0 π) := by
  have m : StrictMonoOn (prim weight) (Icc 0 (π/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (prim_cont weight_cont).continuousOn
    rw [interior_Icc]
    intro s u
    rw [(prim_d weight_cont s).deriv]
    exact Real.sqrt_pos.mpr (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos,u.1],u.2⟩)
  intro s x t y l
  have u := m (show s/2 ∈ Icc 0 (π/2) from ⟨by linarith [x.1],by linarith [x.2]⟩)
    (show t/2 ∈ Icc 0 (π/2) from ⟨by linarith [y.1],by linarith [y.2]⟩) (by linarith)
  unfold distance
  linarith [weighted_mono (by linarith : -t/2 ≤ -s/2)]

theorem barrier_strict : StrictMonoOn barrier (Icc 0 π) := by
  intro s a t b h
  have d := distance_strict a b h
  unfold barrier
  nlinarith [distance_nn a.1]

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.barrier_cont
#print axioms MigrationGeometry.Carrier.barrier_strict
