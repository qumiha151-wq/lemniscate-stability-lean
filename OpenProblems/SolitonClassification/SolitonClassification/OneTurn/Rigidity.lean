import SolitonClassification.OneTurn.Cells
import SolitonClassification.Minimum.Winding

/-! # Sharp classification of nonzero turns up to the double circle -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open ClosedSimilarity.Turning
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.OneTurn


open Minimum

/-- No curvature jet with one turn in the full proposed gap can meet
the relaxed force bound. No pointwise similarity law is assumed. -/
theorem exclude_near {θ k v A : ℝ → ℝ} (p : Lifted θ k 1) (j : Jet k v A)
    (lo : 36*π ≤ tau^2*rms k^2) (hi : tau^2*rms k^2 ≤ 16*π^2) :
    ¬ near k A := by
  have eq : tau^2=4*π^2 := by unfold tau;ring
  have a : 18 ≤ tau*rms k^2 := by
    apply le_of_mul_le_mul_left _ tp
    unfold tau at lo ⊢
    linarith only [lo]
  have b := mul_le_mul_of_nonneg_right tu (sq_nonneg (rms k))
  have lb : 1.69 ≤ rms k := by nlinarith only [a,b,rn k]
  have ub : rms k ≤ 2 := by
    have m : rms k^2 ≤ 4 := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos tp)
      linarith only [hi,eq]
    nlinarith only [m]
  obtain ⟨u,z,Y,Q,h⟩ := normalize A (show 0 < rms k by linarith only [lb])
  have up : u ≤ 0.592 := by
    apply le_of_mul_le_mul_right _ h.ht
    linarith only [h.inv,lb]
  obtain ⟨l,d,f⟩ := control j.ck (mean_one p j.ck)
  exact fun w => impossible (h.obstruction p j w f ub up)

theorem exclude_band {θ k v A : ℝ → ℝ} (p : Lifted θ k 1) (j : Jet k v A)
    (lo : 36*π ≤ tau^2*rms k^2) (hi : tau^2*rms k^2 ≤ 16*π^2) :
    ¬ ball k A :=
  fun w => exclude_near p j lo hi (near_of_ball w)

theorem exclude_near_signed {θ k v A : ℝ → ℝ} {n : ℝ} (hn : n=1 ∨ n= -1)
    (p : Lifted θ k n) (j : Jet k v A) (lo : 36*π ≤ tau^2*rms k^2)
    (hi : tau^2*rms k^2 ≤ 16*π^2) : ¬ near k A := by
  rcases hn with rfl|rfl
  · exact exclude_near p j lo hi
  exact fun w => exclude_near (Minimum.reverse p) j.flip (by rwa [flip_rms]) (by rwa [flip_rms])
    (near_flip w)

theorem exclude_signed {θ k v A : ℝ → ℝ} {n : ℝ} (hn : n=1 ∨ n= -1)
    (p : Lifted θ k n) (j : Jet k v A) (lo : 36*π ≤ tau^2*rms k^2)
    (hi : tau^2*rms k^2 ≤ 16*π^2) : ¬ ball k A :=
  fun w => exclude_near_signed hn p j lo hi (near_of_ball w)

open Physical

theorem one_turn_round (C : ClosedUnitFrenetCurve) {n : ℤ} (hn : n=1 ∨ n= -1)
    (turns : (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=n*tau)
    (cap : C.period*bending C ≤ 16*π^2) (w : loss C ≤ 0) : Round C := by
  rcases le_total (C.period*bending C) (36*π) with low|high
  · rcases sublevel C (low.trans Minimum.price) w with h|h
    · rw [turns] at h
      rcases hn with rfl|rfl <;> norm_num at h <;> linarith only [h,tp]
    exact h
  have nc : (n:ℝ)=1 ∨ (n:ℝ)= -1 := by rcases hn with rfl|rfl <;> norm_num
  rw [←bending_scale] at high cap
  exact (exclude_signed nc (lift_integer C n turns) (normalized C) high cap (loss_ball w)).elim

def Double (C : ClosedUnitFrenetCurve) : Prop :=
  ∃ (K : ℝ) (O B : ℂ), (K*C.period=2*tau ∨ K*C.period= -2*tau) ∧
    (∀ s,C.k s=K) ∧ B≠0 ∧ ∀ s,(C.x s:ℂ)+(C.y s:ℂ)*Complex.I=
      O+B*Complex.exp (((K*s:ℝ):ℂ)*Complex.I)

theorem Double.energy {C : ClosedUnitFrenetCurve} (h : Double C) :
    C.period*bending C=16*π^2 := by
  obtain ⟨K,_,_,b,g,_⟩ := h
  have r : (K*C.period)^2=4*tau^2 := by rcases b with i|i <;> rw [i] <;> ring
  rw [bending,C.positionCurvature_eq]
  simp only [g,intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  rw [tau] at r;linarith only [r]

theorem maximal_winding (C : ClosedUnitFrenetCurve) {n : ℤ} (hn : n=2 ∨ n= -2)
    (turns : (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=n*tau)
    (cap : C.period*bending C ≤ 16*π^2) : Double C := by
  have j := normalized C
  have a := lift_integer C n turns
  have u := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => a.d t) (j.ck.intervalIntegrable 0 tau)
  have m : av (k C)=n := by
    have r := a.inc 0
    rw [zero_add] at r
    rw [av_def] at u
    apply mul_left_cancel₀ tp.ne'
    linarith only [r,u]
  have z : (n:ℝ)^2=4 := by rcases hn with rfl|rfl <;> norm_num
  have y : rms (k C)^2 ≤ 4 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos tp)
    rw [bending_scale,tau]
    linarith only [cap]
  let f (s : ℝ) := k C s-n
  have g : rms f^2=0 := by
    apply le_antisymm _ (sq_nonneg _)
    have i (t : ℝ) : f t^2=k C t^2-2*(n:ℝ)*k C t+(n:ℝ)^2 := by unfold f;ring
    have cc := j.ck
    rw [rsq,av_eq i,av_add (by fun_prop) continuous_const,av_c,
      av_sub (by fun_prop) (by fun_prop),av_sm,←rsq,m]
    linarith only [z,y]
  have fixed (s : ℝ) : k C s = n := sub_eq_zero.mp
    (rigid_rms (f:=f) (j.ck.fun_sub continuous_const) (j.pk.comp (fun t => t-n)) g s)
  let K := (n:ℝ)*tau/C.period
  have e : K*C.period=2*tau ∨ K*C.period= -2*tau := by
    unfold K;rw [div_mul_cancel₀ _ C.period_pos.ne']
    rcases hn with rfl|rfl <;> norm_num
  have nz : K ≠ 0 := by
    intro h
    rcases e with i|i <;> rw [h,zero_mul] at i <;> linarith only [i,tp]
  have hK (s : ℝ) : C.k s=K := by
    have b := fixed (s/scale C)
    rw [k,mul_div_cancel₀ _ (positive C).ne',scale] at b
    unfold K
    have t := C.period_pos
    field_simp [tp.ne'] at b ⊢
    linarith only [b]
  obtain ⟨O,B,i,r⟩ := C.low_bending_circle_parametrization K nz hK
  exact ⟨K,O,B,e,hK,i,r⟩

/-- At or below the double-circle energy the only nonzero-turn slices
with nonpositive loss are circles. Both winding numbers are explicit. -/
theorem rigid (C : ClosedUnitFrenetCurve) (cap : C.period*bending C ≤ 16*π^2)
    (w : loss C ≤ 0) :
    (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=0 ∨ Round C ∨ Double C := by
  obtain ⟨n,e⟩ := total_turn C
  have m := (wind_bound C).trans cap
  rw [e,mul_pow] at m
  have s : (n:ℝ)^2 ≤ 4 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos tp)
    unfold tau at m ⊢;linarith only [m]
  have g : -2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2 := by constructor <;> nlinarith only [s]
  have i : -2 ≤ n ∧ n ≤ 2 := by exact_mod_cast g
  rcases show n=0 ∨ (n=1 ∨ n= -1) ∨ n=2 ∨ n= -2 by omega with p|p|p
  · left;simpa only [p,Int.cast_zero,zero_mul] using e
  · exact Or.inr (Or.inl (one_turn_round C p e cap w))
  exact Or.inr (Or.inr (maximal_winding C p e cap))

end ClosedSimilarity.OneTurn

#print axioms ClosedSimilarity.OneTurn.exclude_near
#print axioms ClosedSimilarity.OneTurn.exclude_band
#print axioms ClosedSimilarity.OneTurn.exclude_near_signed
#print axioms ClosedSimilarity.OneTurn.exclude_signed
#print axioms ClosedSimilarity.OneTurn.one_turn_round
#print axioms ClosedSimilarity.OneTurn.maximal_winding
#print axioms ClosedSimilarity.OneTurn.rigid
