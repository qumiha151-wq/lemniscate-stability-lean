import LengthGrowth.Barrier.Shooting

/-! Extension to both infinite ends. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Barrier
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open LengthGrowth.RotatingFront
open Tail Matching Short
open Real Terminal

private theorem tube_transfer : Short.tube * exp (-(64/5)) ≤ 2/10^10 := by
  have base : (60000:ℝ) ≤ exp (64/5) := by
    calc
      _ ≤ ((1/4:ℝ)+1)^50 := by norm_num
      _ ≤ (exp (1/4))^50 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) 50
      _ = exp ((↑(50:ℕ):ℝ)*(1/4)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by norm_num)
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  unfold Short.tube
  linarith only [base]

theorem transfer {a : Profile}
    (h : ∀ t : ℝ, 0 ≤ t →
      ‖readout (profileState a (48+t))‖ ≤ Short.tube * exp (-t/5)) (s : ℝ) (hs : 112 ≤ s) :
    ‖readout (profileState a s)‖ ≤ (2/10^10) * exp (-(s-112)/8) := by
  have ht := h (s-48) (by linarith)
  rw [show 48+(s-48) = s by ring] at ht
  have he : exp (-(s-48)/5) ≤ exp (-(64/5) + -(s-112)/8) :=
    Real.exp_le_exp.mpr (by linarith)
  apply ht.trans
  apply (mul_le_mul_of_nonneg_left he tube_pos.le).trans
  rw [exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right tube_transfer (exp_pos _).le

theorem extend_parity {a : Profile}
    (h : ∀ s, 0 ≤ s → profileState a (-s) = Matching.flip (profileState a s)) (s : ℝ) :
    a.k (-s) = -a.k s ∧ a.p (-s) = a.p s ∧ a.F (-s) = -a.F s ∧ a.G (-s) = -a.G s := by
  have pos (t : ℝ) (ht : 0 ≤ t) :
      a.k (-t) = -a.k t ∧ a.p (-t) = a.p t ∧ a.F (-t) = -a.F t ∧ a.G (-t) = -a.G t := by
    have e := h t ht
    exact ⟨congrFun e 0,congrFun e 1,congrFun e 2,congrFun e 3⟩
  rcases le_total 0 s with hs|hs
  · exact pos s hs
  have hn := pos (-s) (by linarith)
  rw [neg_neg] at hn
  obtain ⟨k,p,f,g⟩ := hn
  exact ⟨by linarith, p.symm, by linarith, by linarith⟩

variable {y v w : Lines} {r : List ℤ}

theorem Sound.front (h : Sound y v w r) (e : Fits y v w) :
    ∃ a : Profile, Matching.Front a ∧ 0 < a.w ∧ a.w < 1/8 := by
  obtain ⟨a,p,hp,hk,hf,hg,_,ha,hs,ht⟩ := h.realizes e
  have init : profileState a 0 = trial y v w p 0 :=
    (ha 0 (by constructor <;> norm_num)).trans (flight_start y v w p)
  rw [e.initial] at init
  have slope : a.p 0 = seedP+slopeShift p := congrFun init 1
  have spin : a.w = seedW+spinShift p := congrFun init 4
  have u := abs_lt.mp (shift_bounds hp).1
  have b := abs_lt.mp (shift_bounds hp).2
  have sl : -2377542/10^6 < a.p 0 ∧ a.p 0 < -2377541/10^6 := by
    rw [slope]
    unfold seedP
    constructor <;> linarith only [u]
  have fr : 115035/10^6 < a.w ∧ a.w < 115036/10^6 := by
    rw [spin]
    unfold seedW
    constructor <;> linarith only [b]
  exact ⟨a,⟨⟨hk,hf,hg⟩,sl,fr,extend_parity hs,transfer ht⟩,by linarith only [fr],
    by linarith only [fr]⟩

end

end LengthGrowth.Barrier
