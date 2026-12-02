import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

noncomputable section
namespace ClosedSimilarity.RamifiedBounded

theorem scaled_period_disk_bound {a b u v w j l:ℂ} {d L M:ℝ} (dp:0<d) (dL:d≤L) (m0:0≤M) (base:1≤L*M)
    (ac:‖a‖≤M^4) (bc:‖b‖≤L*M^5)
    (vB:‖v‖≤4*‖u‖/d) (wB:‖w‖≤16*‖u‖/d^2) (jB:‖j‖≤96*‖u‖/d^3)
    (lB:‖l‖≤768*‖u‖/d^4)
    (eq:2*(u*l-v*j)+(3*(u^2*v^2)+5*(u^3*w))+u^6-2*a*u^2-2*b*v=0) :
    d*‖u‖≤16*(L*M) := by
  let A:=d*‖u‖
  have relation : u^6= -(2*u*l)+(2*v*j)+(-(3*u^2*v^2))+(-(5*u^3*w))+(2*a*u^2)+(2*b*v) := by
    linear_combination eq
  have tri : ‖u‖^6≤2*‖u‖*‖l‖+2*‖v‖*‖j‖+3*‖u‖^2*‖v‖^2+5*‖u‖^3*‖w‖+2*‖a‖*‖u‖^2+2*‖b‖*‖v‖ := by
    rw [←norm_pow,relation]
    calc _ ≤ ‖-(2*u*l)‖+‖2*v*j‖+‖-(3*u^2*v^2)‖+‖-(5*u^3*w)‖+‖2*a*u^2‖+‖2*b*v‖ := by
                grw [norm_add_le,norm_add_le,norm_add_le,norm_add_le,norm_add_le]
         _ = _ := by simp [norm_pow]
  have weighted : A^6≤2304*A^2+128*A^4+2*‖a‖*A^2*d^4+8*‖b‖*A*d^4 := by
    calc A^6 = d^6*‖u‖^6 := mul_pow _ _ _
         _ ≤ d^6*(2*‖u‖*(768*‖u‖/d^4)+2*(4*‖u‖/d)*(96*‖u‖/d^3)+
             3*‖u‖^2*(4*‖u‖/d)^2+5*‖u‖^3*(16*‖u‖/d^2)+2*‖a‖*‖u‖^2+2*‖b‖*(4*‖u‖/d)) := by
               apply mul_le_mul_of_nonneg_left _ (by positivity)
               apply tri.trans
               gcongr
         _ = _ := by dsimp [A];field_simp;ring
  let B:=L*M
  have lp := dp.trans_le dL
  have ha : ‖a‖*d^4 ≤ B^4 := by
    calc _ ≤ M^4*L^4 := by gcongr
         _ = _ := by dsimp [B];ring
  have hb : ‖b‖*d^4 ≤ B^5 := by
    calc _ ≤ (L*M^5)*L^4 := by gcongr
         _ = _ := by dsimp [B];ring
  change A ≤ 16*B
  by_contra! bad
  let X:=A/16
  have bx : B≤X := by dsimp [X];linarith
  have x1 : 1≤X := base.trans bx
  have x0 : 0≤X := zero_le_one.trans x1
  have a0 : 0≤A := by dsimp [A];positivity
  have u4 : ‖a‖*d^4≤X^4 := ha.trans (by gcongr)
  have u5 : ‖b‖*d^4≤X^5 := hb.trans (by gcongr)
  have t4 := mul_le_mul_of_nonneg_right u4 (sq_nonneg A)
  have t5 := mul_le_mul_of_nonneg_right u5 a0
  have w' : A^6≤2304*A^2+128*A^4+2*X^4*A^2+8*X^5*A := by linarith only [weighted,t4,t5]
  have ax : A=16*X := by dsimp [X];ring
  rw [ax] at w'
  have s2 : X^2≤X^6 := pow_le_pow_right₀ x1 (by decide)
  have s4 : X^4≤X^6 := pow_le_pow_right₀ x1 (by decide)
  nlinarith only [w',s2,s4,pow_pos (zero_lt_one.trans_le x1) 6]

#print axioms scaled_period_disk_bound
end ClosedSimilarity.RamifiedBounded
