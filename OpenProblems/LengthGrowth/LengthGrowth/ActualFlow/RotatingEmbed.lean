import LengthGrowth.ActualFlow.RotatingMesh
import LengthGrowth.ActualFlow.RotatingTaylor
import LengthGrowth.ActualFlow.TailPlane

noncomputable section
namespace LengthGrowth.RotatingFront.Matching
open Tail

def readout (y : State) : V4 := ![y 0-1,y 1,y 2-1/2,y 3+y 4]
def embed (w : ℝ) (x : V4) : State := ![x 0+1,x 1,x 2+1/2,x 3-w,w]

def row (i : Fin 5) : State →L[ℝ] ℝ := ContinuousLinearMap.proj i
def extract : State →L[ℝ] V4 := quad (row 0) (row 1) (row 2) (row 3 + row 4)
@[simp] theorem row_app (i : Fin 5) (x : State) : row i x = x i := rfl

theorem extract_le : ‖extract‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i <;> simp [extract] <;>
    linarith only [coord u 0, coord u 1, coord u 2, coord u 3, coord u 4,
      abs_add_le (u 3) (u 4), norm_nonneg u]

theorem row_le (i : Fin 5) : ‖row i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  simpa only [row_app,Real.norm_eq_abs,one_mul] using coord u i

theorem embed_read (x y : State) :
    embed (x 4+y 4) (readout x+extract y) = x+y := by
  funext i
  fin_cases i <;> simp [embed,readout,extract] <;> ring

theorem read_embed (w : ℝ) (x : V4) : readout (embed w x) = x := by
  apply eq4 <;> simp [embed,readout]

/-- The tail solves its equation in arclength. The finite mesh uses time
eight times as fast. The last component of the embedding stays constant. -/
theorem embed_deriv {h : ℝ → V4} {w z t : ℝ}
    (dh : HasDerivAt h (linear w (h (t/8)) + reaction (h (t/8)) z) (t/8)) :
    HasDerivAt (fun r => embed (w+z) (h (r/8)))
      (field (embed (w+z) (h (t/8)))) t := by
  have lin (x : V4) : linear w x =
      ![x 1, -3/2*x 0+x 2, -w*x 0+x 3, -1/2*x 0-x 2] := by
    apply eq4 <;> rfl
  rw [lin] at dh
  have dh' := dh.scomp t ((hasDerivAt_id' t).div_const 8)
  have dc (i : Fin 4) := hasDerivAt_pi.mp dh' i
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · apply ((dc 0).add_const 1).congr_deriv
    simp [field,motion,embed,reaction]
  · apply (dc 1).congr_deriv
    simp [field,motion,embed,reaction,cubic]
    ring
  · apply ((dc 2).add_const (1/2:ℝ)).congr_deriv
    simp [field,motion,embed,reaction]
    ring
  · apply ((dc 3).sub_const (w+z)).congr_deriv
    simp [field,motion,embed,reaction]
    ring
  · exact (hasDerivAt_const t (w+z)).congr_deriv (by simp [field,motion])

end LengthGrowth.RotatingFront.Matching
#print axioms LengthGrowth.RotatingFront.Matching.embed_deriv
