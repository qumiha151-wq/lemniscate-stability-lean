import LengthGrowth.ActualFlow.RotatingTable

noncomputable section
namespace LengthGrowth.RotatingFront.Short
open Tail Matching

def shot : ℝ := 3/10^8
def tube : ℝ := 12/10^6
def last : ℝ := 37/10^7

theorem shot_pos : 0 < shot := by norm_num [shot]
theorem tube_pos : 0 < tube := by norm_num [tube]

/-- The four-coordinate approximation. On five-coordinate variations
the matrix used in the integer tests is coarse.comp extract. -/
def coarse : V4 →L[ℝ] V2 :=
  pair ((-18162/100000 : ℝ) • at4 0 + (57913/100000 : ℝ) • at4 1 + at4 2)
    ((-87855/100000 : ℝ) • at4 0 + (-51701/100000 : ℝ) • at4 1 + at4 3)

theorem coarse_norm : ‖coarse‖ ≤ 4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i <;> simp [coarse] <;>
    apply (abs_add_le _ _).trans <;>
    apply (add_le_add_left (abs_add_le _ _) _).trans <;>
    rw [abs_mul,abs_mul] <;> norm_num <;>
    linarith only [coord4 x 0,coord4 x 1,coord4 x 2,coord4 x 3,norm_nonneg x]

/-- The end of the finite computation. Errors have four coordinates
because the frequency is conserved exactly. Lipschitz bounds here use the
ordinary norm on the shooting square. -/
structure Endpoint where
  x₀ : V4
  W : V2 →L[ℝ] State
  e : V2 → V4
  nominal : ‖x₀‖ ≤ 35/10^7
  residual : ‖coarse x₀‖ ≤ 1/10^10
  response : ‖ContinuousLinearMap.id ℝ V2 - coarse.comp (extract.comp W)‖ ≤ 1/1000
  columns : ‖W‖ ≤ 2
  freq : ‖(row 4).comp W‖ ≤ 1
  size : ∀ v, ‖v‖ ≤ shot → ‖e v‖ ≤ 1/10^9
  lip : ∀ v u, ‖v‖ ≤ shot → ‖u‖ ≤ shot → ‖e v - e u‖ ≤ 1/30 * ‖v-u‖

namespace Endpoint
variable (d : Endpoint)

def x (v : V2) : V4 := d.x₀ + extract (d.W v) + d.e v
def z (v : V2) : ℝ := d.W v 4

def defect := ContinuousLinearMap.id ℝ V2 - coarse.comp (extract.comp d.W)

theorem z_lip (v u : V2) : |d.z v - d.z u| ≤ ‖v-u‖ := by
  change |((row 4).comp d.W) v - ((row 4).comp d.W) u| ≤ _
  rw [←map_sub, ←Real.norm_eq_abs]
  simpa only [one_mul] using (((row 4).comp d.W).le_opNorm (v-u)).trans
    (mul_le_mul_of_nonneg_right d.freq (norm_nonneg _))

theorem z_bound {v : V2} (hv : ‖v‖ ≤ shot) : |d.z v| ≤ shot := by
  simpa [z] using (d.z_lip v 0).trans (by simpa using hv : ‖v-(0:V2)‖ ≤ shot)

theorem linear_bound (v : V2) : ‖extract (d.W v)‖ ≤ 4 * ‖v‖ := by
  have c := ((extract.comp d.W).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul extract_le d.columns (norm_nonneg _) (by norm_num))) (norm_nonneg v))
  norm_num at c
  exact c

theorem x_bound {v : V2} (hv : ‖v‖ ≤ shot) : ‖d.x v‖ ≤ last := by
  unfold x
  apply (norm_add_le _ _).trans
  apply (add_le_add ((norm_add_le _ _).trans (add_le_add d.nominal (d.linear_bound v)))
    (d.size v hv)).trans
  unfold last
  unfold shot at hv
  linarith only [hv]

theorem x_lip {v u : V2} (hv : ‖v‖ ≤ shot) (hu : ‖u‖ ≤ shot) :
    ‖d.x v - d.x u‖ ≤ 121/30 * ‖v-u‖ := by
  unfold x
  rw [add_sub_add_comm, add_sub_add_left_eq_sub, ←map_sub, ←map_sub]
  apply (norm_add_le _ _).trans
  exact (add_le_add (d.linear_bound _) (d.lip v u hv hu)).trans (by linarith)

end Endpoint
end LengthGrowth.RotatingFront.Short
#print axioms LengthGrowth.RotatingFront.Short.Endpoint.x_bound
#print axioms LengthGrowth.RotatingFront.Short.Endpoint.x_lip
