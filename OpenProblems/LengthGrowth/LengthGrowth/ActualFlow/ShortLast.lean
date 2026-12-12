import LengthGrowth.ActualFlow.ShortEndpoint
import LengthGrowth.ActualFlow.TailDyadic

/-! Exact dyadic values at the last node of the 64-segment shooting calculation.
The tests below use these values alone, independently of any propagation argument. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Short
open Tail Matching
set_option maxHeartbeats 1500000

def Y48 : State :=
  ![340281884264854362388270563355605039409 / 2^128,
    1160281808601188942124929012847700 / 2^128,
    170140423844918410428251675001569974679 / 2^128,
    -39144312739956820668417646887661938591 / 2^128,
    39144488583636033607224698318675318085 / 2^128]

def W48Left : State :=
  ![-34816308823431967665493652501301647180 / 2^128,
    287815867656092157795929274008231549093 / 2^128,
    167275803099468113747353741978852309190 / 2^128,
    118217249866001626371119361893139340160 / 2^128,
    -456075370088313552631892126203904 / 2^128]

def W48Right : State :=
  ![-203016879221777975701074956605578764257 / 2^128,
    -34816082638361598175212196044988601007 / 2^128,
    -16708884143943964072341564472767812670 / 2^128,
    143921456499530534607793691074796688458 / 2^128,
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

#print axioms last_omega
#print axioms last_freq_apply
#print axioms last_nominal
#print axioms last_residual
#print axioms last_response
#print axioms last_columns
#print axioms last_freq

end LengthGrowth.RotatingFront.Short
