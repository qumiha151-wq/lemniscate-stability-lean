import BernoulliFlow.TimeLimit

/-! # Uniform exponential smallness in the intrinsic time -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

namespace BernoulliFlow


namespace Evolution

open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning OneTurnFlow
open Contraction Entry

open Smoothing (slice slice_eq Family)
variable {c : ForwardImmersion} {s t : ℝ}

abbrev Field := ℝ → ℝ → ℝ

def dec (c : ForwardImmersion) (b t : ℝ) := exp (-b*time c t)
theorem dec_pos (c : ForwardImmersion) (b t : ℝ) : 0<dec c b t := exp_pos _
theorem dec_le {a b : ℝ} (h : a≤b) (ht : 0≤t) : dec c b t≤dec c a t :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (time_nn c ht))
theorem dec_one {b : ℝ} (h : 0≤b) (ht : 0≤t) : dec c b t≤1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (time_nn c ht))
theorem dec_half (c : ForwardImmersion) (b t : ℝ) : dec c (b/2) t^2=dec c b t := by
  rw [sq,dec,←exp_add,dec];congr 1;ring

def Bounded (f : Field) : Prop :=
  ∃ M : ℝ,0<M ∧ ∀ᶠ t in atTop, ∀ x, |f t x| ≤ M

def Rapid (c : ForwardImmersion) (f : Field) : Prop :=
  ∃ b M : ℝ,0<b ∧ 0<M ∧ ∀ᶠ t in atTop, ∀ x, |f t x| ≤ M*dec c b t

variable {f g : Field}

theorem Rapid.bounded (h : Rapid c f) : Bounded f := by
  obtain ⟨b,M,bp,mp,u⟩ := h
  refine ⟨M,mp,?_⟩
  filter_upwards [u,eventually_ge_atTop (0:ℝ)] with t v ht
  exact fun x => (v x).trans (mul_le_of_le_one_right mp.le (dec_one bp.le ht))

theorem Rapid.add (a : Rapid c f) (b : Rapid c g) :
    Rapid c (fun t x => f t x+g t x) := by
  obtain ⟨u,M,up,mp,h⟩ := a
  obtain ⟨v,N,vp,np,k⟩ := b
  refine ⟨min u v,M+N,lt_min up vp,by positivity,?_⟩
  filter_upwards [h,k,eventually_ge_atTop (0:ℝ)] with t i j ht
  intro x
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((i x).trans (mul_le_mul_of_nonneg_left (dec_le (min_le_left _ _) ht) mp.le))
    ((j x).trans (mul_le_mul_of_nonneg_left (dec_le (min_le_right _ _) ht) np.le)))

theorem Rapid.mul (a : Rapid c f) (b : Bounded g) :
    Rapid c (fun t x => f t x*g t x) := by
  obtain ⟨u,M,up,mp,h⟩ := a
  obtain ⟨N,np,k⟩ := b
  refine ⟨u,M*N,up,by positivity,?_⟩
  filter_upwards [h,k] with t i j
  intro x;rw [abs_mul,mul_right_comm]
  exact mul_le_mul (i x) (j x) (abs_nonneg _) (mul_pos mp (dec_pos ..)).le

theorem Rapid.sqrt (a : Rapid c f) {M : ℝ} (mp : 0<M)
    (b : ∀ᶠ t in atTop, ∀ x, g t x^2 ≤ M*|f t x|) : Rapid c g := by
  obtain ⟨u,N,up,np,h⟩ := a
  refine ⟨u/2,√(M*N),by positivity,by positivity,?_⟩
  filter_upwards [h,b] with t i j
  intro x
  apply (sq_le_sq₀ (abs_nonneg _) (mul_pos (by positivity) (dec_pos ..)).le).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity),dec_half,mul_assoc]
  exact (j x).trans (mul_le_mul_of_nonneg_left (i x) mp.le)
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.Rapid.sqrt
#print axioms BernoulliFlow.Evolution.Rapid.add
#print axioms BernoulliFlow.Evolution.Rapid.mul
