import LengthGrowth.Barrier.Comparison
import LengthGrowth.ActualFlow.ShortEndpoint
import LengthGrowth.ActualFlow.TailDyadic

/-! Exact end values, frequency and coarse terminal plane. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Barrier
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open LengthGrowth.RotatingFront
open Tail Matching Short

namespace Terminal

def Y48 : State :=
  ![340281884264854362387929258080371718892 / 2^128,
    1160281808601189276071445479649090 / 2^128,
    170140423844918410428450881298981517348 / 2^128,
    -39144312739956820668050734780313230492 / 2^128,
    39144488583636033607224698318675318085 / 2^128]

def W48Left : State :=
  ![-34816308823429514901598582137803667716 / 2^128,
    287815867656088621955961032749283415036 / 2^128,
    167275803099466024296276576067152037152 / 2^128,
    118217249865998627922033413307463762560 / 2^128,
    -456075370088313552631892126203904 / 2^128]

def W48Right : State :=
  ![-203016879221776558610401658742416373996 / 2^128,
    -34816082638363667770331081410218145980 / 2^128,
    -16708884143945186752434595024204638312 / 2^128,
    143921456499528793728007931567891992888 / 2^128,
    -56129748806248248389269916221440 / 2^128]

def W48 : V2 →L[ℝ] State :=
  (at2 0).smulRight W48Left + (at2 1).smulRight W48Right

theorem W48_apply (v : V2) : W48 v = v 0 • W48Left + v 1 • W48Right := rfl

theorem last_omega : Y48 4 = seedW := rfl

theorem last_freq_apply (v : V2) :
    W48 v 4 = (-1473659 / 2^40)*v 0 + (-181365 / 2^40)*v 1 := by
  rw [W48_apply]
  simp [W48Left,W48Right]
  ring

private theorem state2 (a b c d e : ℝ) : (![a,b,c,d,e] : State) 2 = c := rfl
private theorem state3 (a b c d e : ℝ) : (![a,b,c,d,e] : State) 3 = d := rfl
private theorem state4 (a b c d e : ℝ) : (![a,b,c,d,e] : State) 4 = e := rfl
private theorem vector2 (a b c d : ℝ) : (![a,b,c,d] : V4) 2 = c := rfl
private theorem vector3 (a b c d : ℝ) : (![a,b,c,d] : V4) 3 = d := rfl

attribute [local simp] state2 state3 state4 vector2 vector3

theorem last_nominal : ‖readout Y48‖ ≤ 35/10^7 := by
  apply le4 <;> norm_num [readout,Y48]

theorem last_residual : ‖coarse (readout Y48)‖ ≤ 1/10^10 := by
  apply le2 <;> norm_num [coarse,readout,Y48]

private theorem by_columns {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : V2 →L[ℝ] E) {r : ℝ} (hr : 0 ≤ r)
    (a : ‖L ![1,0]‖ ≤ r/2) (b : ‖L ![0,1]‖ ≤ r/2) : ‖L‖ ≤ r := by
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro v
  have e : v = v 0 • (![1,0]:V2) + v 1 • (![0,1]:V2) := by
    apply eq2 <;> simp
  calc
    ‖L v‖ = ‖v 0 • L ![1,0] + v 1 • L ![0,1]‖ := by
      conv_lhs => rw [e,map_add,map_smul,map_smul]
    _ ≤ ‖v 0 • L ![1,0]‖ + ‖v 1 • L ![0,1]‖ := norm_add_le _ _
    _ ≤ ‖v‖*(r/2) + ‖v‖*(r/2) := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact add_le_add (mul_le_mul (coord2 v 0) a (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (coord2 v 1) b (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem last_response :
    ‖ContinuousLinearMap.id ℝ V2 - coarse.comp (extract.comp W48)‖ ≤ 1/1000 := by
  apply by_columns _ (by norm_num) <;> apply le2 <;>
    norm_num [coarse,extract,W48_apply,W48Left,W48Right]

theorem last_columns : ‖W48‖ ≤ 2 := by
  apply by_columns _ (by norm_num) <;>
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr <;> intro i <;>
      fin_cases i <;> norm_num [W48_apply,W48Left,W48Right]

theorem last_freq : ‖(row 4).comp W48‖ ≤ 1 := by
  apply by_columns _ (by norm_num) <;> norm_num [last_freq_apply]

end Terminal

end

end LengthGrowth.Barrier
