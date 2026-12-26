import SolitonClassification.Remainders.FittedArcs

/-! # The mixed term from a short interval at a stress maximum -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Remainders

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
open Complex (I)
variable {U V W Z : ℂ}
variable {n : ℕ}

theorem upper_fitted (h : Fitted d δ C 0 (π/2)) :
    ‖d.U 0‖^2≤1+400000*C^2*δ^2 := by
  have k := h.transport (left_mem_Icc.mpr h.span.le) (right_mem_Icc.mpr h.span.le)
  rw [first_zero,first_end,norm_neg,d.V_norm] at k
  exact k.trans (add_le_add (pow_le_one₀ (d.r_nn _) (d.r_le _)) le_rfl)

theorem subfit (h : Fitted d δ C L X) (j : L≤a) (l : a<X) : Fitted d δ C a X :=
  ⟨h.toRegulated,h.left.trans j,h.right,l,
    fun _ i => h.live _ ⟨j.trans i.1,i.2⟩,fun _ i => h.lower _ ⟨j.trans i.1,i.2⟩⟩

theorem peak_test (h : Fitted d δ C (gate C δ) (π/2)) (k : gate C δ≤1/4) :
    ‖forecast d (π/2) (π/2-δ)‖≤1+150000*C*δ^2 := by
  have t : δ≤gate C δ := by
    unfold gate
    linarith only [le_mul_of_one_le_left h.pos.le h.large,h.pos]
  have i : 1≤π/2-δ := by linarith only [pi_gt_three,t,k]
  have m := subfit h (a:=π/2-δ) (by linarith only [i,k]) (sub_lt_self _ h.pos)
  have a := left_mem_Icc.mpr m.span.le
  have b := right_mem_Icc.mpr m.span.le
  obtain ⟨u,v⟩ := m.peak_frame i a b (by rw [sub_sub_cancel,abs_of_pos h.pos])
  have w := norm_sub_norm_le (forecast d (π/2) (π/2-δ)) (d.V (π/2-δ))
  rw [d.V_norm] at w
  set x := π/2-δ
  have r : ‖forecast d (π/2) x-d.V x‖≤150000*C*δ^2 := by
    rw [unrotate_V d x,forecast,sub_sub_sub_comm,←mul_sub,←mul_sub]
    exact (norm_sub_le ..).trans ((add_le_add ((cos_bound ..).trans v)
      ((sin_bound ..).trans u)).trans_eq (by ring))
  linarith only [w,r,d.r_le x]

end

/-! ## Control the mixed term at a stress maximum -/

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
open Complex (I)
variable {U V W Z : ℂ}
variable {n : ℕ}

theorem clip (h : Fitted d δ C (gate C δ) (π/2)) (k : gate C δ≤1/4) :
    ‖forecast d (π/2) (π/2-δ)‖^2≤1+450000*C*δ^2 := by
  have a := h.pos
  have b := h.cp
  have p : 150000*C*δ^2≤1 := by
    unfold gate at k
    linarith only [k,mul_le_mul_of_nonneg_left h.small (mul_pos b a).le,mul_pos b a]
  have q := pow_le_pow_left₀ (norm_nonneg _) (peak_test h k) 2
  linarith only [q,mul_le_mul_of_nonneg_left p (by positivity : 0≤150000*C*δ^2)]

theorem peak_pair (h : Fitted d δ C (gate C δ) (π/2)) (k : gate C δ≤1/4)
    (w : d.r (π/2)=1) (j : pairing (d.second (π/2)) (d.first (π/2))≤0) :
    -1000000*C*δ≤pairing (d.second (π/2)) (d.first (π/2)) := by
  have a := h.pos
  have u := clip h k
  have b : ‖d.first (π/2)‖=1 := by rw [first_end,norm_neg,d.V_norm,w]
  rw [forecast,cos_pi_div_two_sub,sin_pi_div_two_sub,scaled_sub,b,one_pow,mul_one] at u
  have v : δ≤1/4 := by
    unfold gate at k
    linarith only [k,le_mul_of_one_le_left a.le h.large,a]
  have i : δ∈Icc 0 (π/2) := ⟨a.le,by linarith only [pi_gt_three,v]⟩
  have m := half_sin a.le i.2
  have c := cos_near i v
  have t : δ/2≤2*sin δ*cos δ := by nlinarith only [a,c,m]
  have r := mul_le_mul_of_nonpos_right t j
  have e : sin δ^2≤δ^2 := by
    rw [←sq_abs,←sq_abs δ]
    exact pow_le_pow_left₀ (abs_nonneg _) abs_sin_le_abs 2
  apply le_of_mul_le_mul_right _ a
  linarith only [u,r,e,sin_sq_add_cos_sq δ,mul_nonneg (sq_nonneg (sin δ))
    (sq_nonneg ‖d.second (π/2)‖),mul_le_mul_of_nonneg_right h.large (sq_nonneg δ),sq_nonneg δ]

end

/-! ## Compare the original position with the projected square -/

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
open Complex (I)
variable {U V W Z : ℂ}
variable {n : ℕ}

theorem compare_pair (h : Fitted d δ C L X) (i : x∈Icc L X) (j : y∈Icc L X) :
    |pairing (d.second x) (d.first x)-pairing (d.second y) (d.first y)|≤
      300000*C^2*δ := by
  have r := h.cp
  have a := h.pos
  have p := (pair_abs (d.second x-d.second y) (d.first x)).trans
    (mul_le_mul (h.coarse_frame j i).2 (h.first_cap x) (norm_nonneg _) (by positivity))
  have q := (pair_abs (d.second y) (d.first x-d.first y)).trans
    (mul_le_mul (h.second_cap y) (h.coarse_frame j i).1 (norm_nonneg _) (by positivity))
  rw [pair_sub_fst] at p
  rw [pair_sub] at q
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp p,abs_le.mp q]

theorem unrotate_square (d : Face) (x : ℝ) :
    ‖d.U x‖^2=cos x^2*‖d.first x‖^2+sin x^2*‖d.second x‖^2+
      2*cos x*sin x*pairing (d.second x) (d.first x) := by
  have h := scaled_sub (d.first x) (d.second x) (cos x) (-sin x)
  rw [Complex.ofReal_neg,neg_mul,sub_neg_eq_add,pair_comm] at h
  rw [unrotate_U d x,h]
  ring

theorem position_lower (d : Face) (i : x∈Icc 0 (π/2))
    (m : 0≤M) (l : 0≤L) (j : 1≤‖d.first x‖^2+M)
    (u : -L≤pairing (d.second x) (d.first x)) :
    1≤‖d.U x‖^2+M+x^2+2*x*L := by
  have a := quarter_cosine i
  have b := (div_nonneg i.1 (by norm_num : (0:ℝ)≤2)).trans (half_sin i.1 i.2)
  have t := Real.sin_le i.1
  have v : cos x*sin x≤x := (mul_le_of_le_one_left b (cos_le_one _)).trans t
  have p := mul_le_mul_of_nonneg_left u (by positivity : 0≤2*cos x*sin x)
  have e : cos x^2≤1 := by nlinarith only [sin_sq_add_cos_sq x,sq_nonneg (sin x)]
  rw [unrotate_square d x]
  linarith only [p,mul_le_mul_of_nonneg_left j (sq_nonneg (cos x)),
    mul_le_mul_of_nonneg_right e m,mul_le_mul_of_nonneg_right v l,
    sin_sq_add_cos_sq x,pow_le_pow_left₀ b t 2,mul_nonneg (sq_nonneg (sin x))
      (sq_nonneg ‖d.second x‖)]

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.upper_fitted
#print axioms ClosedSimilarity.Limits.Remainders.peak_test
#print axioms ClosedSimilarity.Limits.Remainders.peak_pair
#print axioms ClosedSimilarity.Limits.Remainders.position_lower
