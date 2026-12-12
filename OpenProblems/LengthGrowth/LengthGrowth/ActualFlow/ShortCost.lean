import LengthGrowth.ActualFlow.ShortSamples
import LengthGrowth.ActualFlow.ShortBudget
import LengthGrowth.ActualFlow.ShortExtraction
noncomputable section
open Real Set Polynomial
namespace LengthGrowth.RotatingFront.Short.Packed
open Matching Tail Signed

/-- Absolute-sum row test and the combined defect budget, after clearing
all denominators. The bounds a and b are on scaled integer defects. -/
def columnsFit (i : ℕ) (w : FrameP) : Prop :=
  ∀ r, (magp 56 (w 0 r) 0 + magp 56 (w 1 r) 0) * 10^12 ≤
    ((Budget.row i).z : ℤ) * grid

def costFits (i : ℕ) (a b : ℤ) : Prop :=
  (10^8*a + 3*b) * 10^40 ≤ ((Budget.row i).e : ℤ) * 10^8 * (2*grid^3)

theorem columns_fit {i : ℕ} {w : FrameP} (h : columnsFit i w) (r : Fin 5) :
    Signed.cap 56 (w 0 r) 0 + Signed.cap 56 (w 1 r) 0 ≤ Budget.Z i := by
  unfold Signed.cap Budget.Z
  rw [←add_div,div_le_div_iff₀ grid_pos (by norm_num)]
  exact_mod_cast h r

theorem cost_fits {i : ℕ} {a b : ℤ} (h : costFits i a b) :
    (a:ℝ)/unitScale + shot*((b:ℝ)/unitScale) ≤ Budget.eps i := by
  have c : ((10:ℝ)^8*a+3*b)*10^40 ≤ (Budget.row i).e*10^8*unitScale := by
    unfold unitScale
    exact_mod_cast h
  have p := unitScale_pos
  unfold shot Budget.eps
  field_simp
  linarith only [c]

theorem frame_diff (y : VectorP) (w dw : FrameP) (x : ℝ) (v : V2) :
    ((tangent (sample y x)).comp (response w x) - head4.comp (response dw x)) v =
      v 0 • (tangent (sample y x) (sample (w 0) x) - head4 (sample (dw 0) x)) +
      v 1 • (tangent (sample y x) (sample (w 1) x) - head4 (sample (dw 1) x)) := by
  simp only [sub_apply,ContinuousLinearMap.comp_apply,
    response_apply,map_add,map_smul,smul_sub]
  abel

theorem residual_of_integers {i : ℕ} {y dy : VectorP} {w dw : FrameP}
    {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (cost : costFits i a b)
    (hy : Good 136 y) (hd : Good 144 dy) (hw : ∀ j, Good 136 (w j))
    (hdw : ∀ j, Good 144 (dw j))
    (boundY : 169 * Ysquare y dy ≤ a^2) (boundW : 338 * Wsquare y w dw ≤ b^2)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    Residual (sample y x) (sample dy x) (response w x) (response dw x) (Budget.eps i) := by
  have p := unitScale_pos
  have a0 : (0:ℝ) ≤ a := by exact_mod_cast ha
  have b0 : (0:ℝ) ≤ b := by exact_mod_cast hb
  refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ shot_pos.le)) (cost_fits cost)
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro r
    rw [Real.norm_eq_abs,nominal_formula,abs_div,abs_of_pos p]
    exact div_le_div_of_nonneg_right (nominal_estimate hy hd ha boundY hx r) p.le
  · apply row_norm (by positivity) _ _ _ (frame_diff y w dw x)
    intro r
    rw [variation_formula,variation_formula,abs_div,abs_div,abs_of_pos p,←add_div]
    exact div_le_div_of_nonneg_right (response_estimate hy hw hdw hb boundW hx r) p.le

end LengthGrowth.RotatingFront.Short.Packed

#print axioms LengthGrowth.RotatingFront.Short.Packed.residual_of_integers
