import CentroidEscape.Intrinsic.Control
import Mathlib.Topology.MetricSpace.Contracting

/-! A fixed point imposing the three exact endpoint conditions. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace CentroidEscape.Intrinsic
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real
def output (x : FourVec) (a : ℝ) : Param := ![x 1,x 3,a]
def endValue (v : Lines) := output (values v π) (draw v.h π)
def target : Param := ![0,0,π]
def i₀ : Param := ![1,0,0]
def i₁ : Param := ![0,1,0]
def i₂ : Param := ![0,0,1]

def Family.bias (s : Family) := endValue s.y - target
def Family.offset (s : Family) (p : Param) := columns (endValue s.a - i₀)
  (endValue s.b - i₁) (endValue s.c - i₂) p

structure Aligned (s : Family) : Prop where
  center : ‖s.bias‖ ≤ shot/100
  left : ‖endValue s.a - i₀‖ ≤ 1/100
  mid : ‖endValue s.b - i₁‖ ≤ 1/100
  right : ‖endValue s.c - i₂‖ ≤ 1/100

theorem le_three {p : Param} {b : ℝ} (h₀ : |p 0| ≤ b)
    (h₁ : |p 1| ≤ b) (h₂ : |p 2| ≤ b) : ‖p‖ ≤ b := by
  apply (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans h₀)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

theorem output_bound {a : FourVec} {t r : ℝ} (ha : ‖a‖ ≤ r) (ht : |t| ≤ r) :
    ‖output a t‖ ≤ r := le_three ((coord_four a 1).trans ha) ((coord_four a 3).trans ha) ht

theorem output_sub (a b : FourVec) (u v : ℝ) :
    output a u - output b v = output (a-b) (u-v) := by
  funext i
  fin_cases i <;> rfl

theorem predicted_output (s : Family) (p : Param) :
    output (predicted s p π) (angleGuess s p π) =
      target + s.bias + p + s.offset p := by
  funext i
  fin_cases i <;>
    simp [predicted,angleGuess,Family.predict,Family.bias,Family.offset,columns,
      endValue,output,target,i₀,i₁,i₂] <;> ring!

namespace Orbits
variable {s : Family} (z : Orbits s) {p q : Param}

def endError (p : Param) := output (z.deviation p π) (z.angleError p π)

theorem decompose (p : Param) :
    output (z.u p π) (z.θ p π) = target + s.bias + p + s.offset p + z.endError p := by
  rw [←predicted_output,endError,deviation,angleError,←output_sub,add_sub_cancel]

theorem end_bound (h : Sound s) (hp : ‖p‖ ≤ shot) : ‖z.endError p‖ ≤ shot/4 := by
  have ht := right_mem_Icc.mpr pi_pos.le
  apply output_bound _ (z.angle_bound h hp ht)
  exact ((z.inside h hp ht).trans (h.main.small ht)).trans (by linarith only [shot_pos])

theorem end_lip (h : Sound s) (hp : ‖p‖ ≤ shot) (hq : ‖q‖ ≤ shot) :
    ‖z.endError p - z.endError q‖ ≤ ‖p-q‖/4 := by
  have ht := right_mem_Icc.mpr pi_pos.le
  rw [endError,endError,output_sub]
  apply output_bound _ (z.angle_difference h hp hq ht)
  apply (z.together h hp hq ht).trans
  apply (mul_le_mul_of_nonneg_left (h.main.small ht) (ratio_nonneg p q)).trans
  rw [←mul_div_assoc,ratio_mul]
  linarith only [norm_nonneg (p-q)]

end Orbits

end

section

open Real Metric
open scoped NNReal
theorem close_ball {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {r : ℝ} (hr : 0 ≤ r) {f : E → E}
    (base : ‖f 0‖ ≤ r/2)
    (contract : ∀ p q, ‖p‖ ≤ r → ‖q‖ ≤ r → ‖f p - f q‖ ≤ ‖p-q‖/2) :
    ∃ p, ‖p‖ ≤ r ∧ f p = p := by
  let K := closedBall (0:E) r
  have mem (x : E) : x ∈ K ↔ ‖x‖ ≤ r := by simp [K,mem_closedBall]
  have h₀ : (0:E) ∈ K := (mem _).mpr (by simpa)
  have maps : MapsTo f K K := by
    intro x hx
    have b := (mem x).mp hx
    apply (mem _).mpr
    have h := contract x 0 b ((mem _).mp h₀)
    rw [sub_zero] at h
    have a := norm_le_norm_sub_add (f x) (f 0)
    linarith only [b,h,a,base]
  have h : ContractingWith (1/2:ℝ≥0) (maps.restrict f K K) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
    change ‖f x - f y‖ ≤ _ * ‖(x:E)-(y:E)‖
    push_cast
    linarith only [contract x y ((mem _).mp x.2) ((mem _).mp y.2)]
  obtain ⟨x,hx,hf,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete maps h h₀ (edist_ne_top _ _)
  exact ⟨x,(mem _).mp hx,hf⟩

namespace Orbits
variable {s : Family} (z : Orbits s)

def correct (p : Param) := -s.bias - s.offset p - z.endError p

theorem mapping (h : Sound s) (g : Aligned s) : ‖z.correct 0‖ ≤ shot/2 := by
  have e : s.offset 0 = 0 := by simp [Family.offset,columns]
  rw [correct,e,sub_zero]
  apply (norm_sub_le ..).trans
  rw [norm_neg]
  linarith only [g.center,z.end_bound h (show ‖(0:Param)‖ ≤ shot by simpa using shot_pos.le),
    shot_pos]

theorem contraction (h : Sound s) (g : Aligned s) (p q : Param)
    (hp : ‖p‖ ≤ shot) (hq : ‖q‖ ≤ shot) :
    ‖z.correct p-z.correct q‖ ≤ ‖p-q‖/2 := by
  rw [correct,correct,sub_sub_sub_comm,sub_sub_sub_cancel_left]
  apply (norm_sub_le ..).trans
  rw [norm_sub_rev (s.offset q),Family.offset,Family.offset,columns_sub]
  linarith only [columns_bound (p-q) g.left g.mid g.right,z.end_lip h hp hq,norm_nonneg (p-q)]

/-- The columns are chosen in coordinates of the desired *output*.
No computation of an inverse or of derivatives of a flow map is required. -/
theorem close (h : Sound s) (g : Aligned s) :
    ∃ p : Param, ‖p‖ ≤ shot ∧ z.u p π 1 = 0 ∧ z.u p π 3 = 0 ∧ z.θ p π = π := by
  obtain ⟨p,hp,fp⟩ := close_ball shot_pos.le (z.mapping h g) (z.contraction h g)
  have e : output (z.u p π) (z.θ p π) = target := by
    rw [z.decompose]
    unfold correct at fp
    calc
      _ = target + (p - (-s.bias - s.offset p - z.endError p)) := by abel
      _ = _ := by rw [fp,sub_self,add_zero]
  exact ⟨p,hp,congrFun e 0,congrFun e 1,congrFun e 2⟩

end Orbits

end

end CentroidEscape.Intrinsic
