import LengthGrowth.ActualFlow.RotationalCell
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
open Finset
namespace LengthGrowth.RadialWiener

def weight (v:ℝ):=1+|v|
def symbol (v:ℝ):=v^4-(5/2:ℝ)*v^2+2

/-- Uniform ellipticity including the constant and translation modes of
the expanding-circle radial graph. Frequencies may be fractional. -/
theorem symbol_gap (v:ℝ) : weight v^4/256 ≤ symbol v := by
  have square : symbol v=(v^2-5/4)^2+7/16 := by unfold symbol;ring
  by_cases h:|v|≤2
  · have cap:weight v≤3:=by unfold weight;linarith
    have nonneg:0≤weight v:=by unfold weight;positivity
    have p:=pow_le_pow_left₀ nonneg cap 4
    rw [square]
    nlinarith [sq_nonneg (v^2-5/4)]
  · have av:2≤|v|:=le_of_not_ge h
    have w:weight v≤2*|v|:=by unfold weight;linarith
    have p:=pow_le_pow_left₀ (by unfold weight;positivity : 0≤weight v) w 4
    have sq:4≤v^2:=by nlinarith [sq_abs v,sq_nonneg (|v|-2)]
    have high:4*v^2≤v^4:=by nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr sq)]
    have ab : |v|^4=v^4 := calc
      _=(|v|^2)^2:=by ring
      _=(v^2)^2:=by rw [sq_abs]
      _=_:=by ring
    rw [mul_pow,ab] at p
    unfold symbol
    nlinarith

private theorem factor_bound (v M:ℝ) (cap:weight v≤M) (j:ℕ) :
    |v|^j≤weight v*M^(j-1) := by
  cases j with
  | zero => simp [weight]
  | succ k =>
    rw [Nat.succ_sub_one,pow_succ]
    have h:|v|≤M:=(by unfold weight;linarith : |v|≤weight v).trans cap
    calc
      |v|^k*|v|≤M^k*weight v:=mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h _) (by unfold weight;linarith)
        (abs_nonneg _) (pow_nonneg ((abs_nonneg _).trans h) _)
      _=weight v*M^k:=mul_comm _ _

/-- The output derivative and the excess input derivatives can all be
charged to a single largest-frequency factor with four extra powers. -/
theorem tuple_bound {k:ℕ} (hk:0<k) (v:Fin k→ℝ) (j:Fin k→ℕ)
    (ord:∑i,(j i-1)≤3) :
    weight (∑i,v i)*(∏i,|v i|^(j i))≤
      (k:ℝ)*(∑i,weight (v i)^4)*(∏i,weight (v i)) := by
  classical
  let : Nonempty (Fin k):=⟨⟨0,hk⟩⟩
  obtain ⟨a,_,hm⟩:=Finset.exists_max_image (univ:Finset (Fin k)) (fun i=>weight (v i)) univ_nonempty
  let M:=weight (v a)
  have cap (i:Fin k):weight (v i)≤M:=hm i (mem_univ i)
  have pos(i:Fin k):0≤weight (v i):=by unfold weight;positivity
  have m1:1≤M:=by dsimp [M,weight];linarith [abs_nonneg (v a)]
  have out:weight (∑i,v i)≤(k:ℝ)*M:=calc
    weight (∑i,v i)≤1+∑i,|v i|:=by unfold weight;grind [abs_sum_le_sum_abs]
    _≤∑i,weight (v i):=by
      simp only [weight,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      have K:(1:ℝ)≤k:=by exact_mod_cast hk
      linarith
    _≤∑_:Fin k,M:=sum_le_sum (fun i _=>cap i)
    _=(k:ℝ)*M:=by simp
  have pr:∏i,|v i|^(j i)≤(∏i,weight (v i))*M^3:=calc
    _≤∏i,weight (v i)*M^(j i-1):=prod_le_prod (fun _ _=>by positivity) (fun i _=>factor_bound _ _ (cap i) _)
    _=(∏i,weight (v i))*M^(∑i,(j i-1)):=by rw [prod_mul_distrib,prod_pow_eq_pow_sum]
    _≤_:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ m1 ord) (prod_nonneg (fun i _=>pos i))
  have mx:M^4≤∑i,weight (v i)^4:=single_le_sum (fun i _=>pow_nonneg (pos i) _) (mem_univ a)
  calc
    _≤((k:ℝ)*M)*((∏i,weight (v i))*M^3):=mul_le_mul out pr (prod_nonneg (fun _ _=>by positivity)) (by positivity)
    _=(k:ℝ)*M^4*(∏i,weight (v i)):=by ring
    _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mx (by positivity)) (prod_nonneg (fun i _=>pos i))

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.tuple_bound
