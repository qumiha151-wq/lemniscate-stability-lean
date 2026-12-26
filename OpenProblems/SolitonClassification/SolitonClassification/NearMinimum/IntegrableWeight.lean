import SolitonClassification.NearMinimum.CyclicControl

/-! # An integrable comparison weight with an explicit tail primitive -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral Excess
namespace Passage

variable {p : Profile} {c d e x y s t u v R L H A K σ τ q : ℝ}

variable {l r B C ε : ℝ} {f g : Leg} {h : ℝ → ℝ}

def χ (t : ℝ) := √(1000/(1000+t))
def tail (t : ℝ) := χ t^3
def envelope (r t : ℝ) := tail t+tail (r-t)

@[simp] theorem χ_zero : χ 0=1 := by norm_num [χ]
@[simp] theorem tail_zero : tail 0=1 := by simp [tail]
theorem χ_pos (j : 0≤t) : 0<χ t := by unfold χ;positivity
theorem tail_pos (j : 0≤t) : 0<tail t := pow_pos (χ_pos j) _
theorem χ_sq (j : 0≤t) : χ t^2=1000/(1000+t) := Real.sq_sqrt (by positivity)

theorem χ_bound (j : 0≤t) : χ t≤1 := by
  apply le_of_sq_le_sq _ one_pos.le
  rw [χ_sq j,one_pow,div_le_iff₀ (by positivity : 0<(1000:ℝ)+t)]
  linarith

theorem tail_le (j : 0≤t) : tail t≤1 :=
  pow_le_one₀ (χ_pos j).le (χ_bound j)

theorem χ_d (j : 0≤t) : HasDerivAt χ (-tail t/2000) t := by
  have p : 0<1000+t := by positivity
  have q := χ_pos j
  apply (((hasDerivAt_const t (1000:ℝ)).div ((hasDerivAt_id' t).const_add 1000)
    p.ne').sqrt (show 1000/(1000+t)≠(0:ℝ) by positivity)).congr_deriv
  change ((0*(1000+t)-1000*1)/(1000+t)^2)/(2*χ t)=_
  rw [tail,show χ t^3=χ t^2*χ t by ring,χ_sq j]
  field_simp
  have m := (eq_div_iff p.ne').mp (χ_sq j)
  linarith only [m]

theorem tail_d (j : 0≤t) :
    HasDerivAt tail (-(3*χ t^2/2000)*tail t) t := by
  apply ((χ_d j).pow 3).congr_deriv
  ring

theorem margin (j : 0≤t) : |-(3*χ t^2/2000)*tail t|≤tail t/16 := by
  have m := pow_le_one₀ (χ_pos j).le (χ_bound j) (n:=2)
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤3*χ t^2/2000),
    abs_of_pos (tail_pos j)]
  linarith only [mul_le_mul_of_nonneg_right m (tail_pos j).le,tail_pos j]

theorem χ_limit : Tendsto χ atTop (𝓝 0) := by
  have h := ((tendsto_atTop_add_const_left atTop 1000
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)).const_div_atTop 1000).sqrt
  rw [Real.sqrt_zero] at h
  exact h

end Passage

end

/-! ## Absorb the rotation into the same two endpoint weights -/

section
open Spiral Excess
namespace Passage

variable {p : Profile} {c d e x y s t u v R L H A K σ τ q : ℝ}

variable {l r B C ε : ℝ} {f g : Leg} {h : ℝ → ℝ}

theorem left_bound (j : t∈Icc 0 r) : tail t≤envelope r t :=
  le_add_of_nonneg_right (tail_pos (sub_nonneg.mpr j.2)).le

theorem right_bound (j : t∈Icc 0 r) : tail (r-t)≤envelope r t :=
  le_add_of_nonneg_left (tail_pos j.1).le

theorem envelope_pos (j : t∈Icc 0 r) : 0<envelope r t :=
  (tail_pos j.1).trans_le (left_bound j)

theorem envelope_le (j : t∈Icc 0 r) : envelope r t≤2 := by
  unfold envelope
  linarith only [tail_le j.1,tail_le (sub_nonneg.mpr j.2)]

theorem end_bound (j : 0≤r) : 1≤envelope r r := by
  simpa using right_bound (right_mem_Icc.mpr j)

theorem weight (i : 0≤l) (r : ℝ) : Weight (envelope r) l r := by
  refine ⟨fun _ j => envelope_pos ⟨i.trans j.1,j.2⟩,?_⟩
  intro t j
  have a := i.trans j.1
  have b := sub_nonneg.mpr j.2
  refine ⟨_,(tail_d a).add ((tail_d b).comp t ((hasDerivAt_id' t).const_sub r)),?_⟩
  apply (abs_add_le _ _).trans
  rw [mul_neg_one,abs_neg,envelope]
  linarith only [margin a,margin b]

theorem decay_scale (j : 0≤t) : ν t≤χ t^2 := by
  rw [ν,χ_sq j,←one_div]
  rw [div_le_div_iff₀ (base_pos j) (by positivity : (0:ℝ)<1000+t)]
  unfold base;linarith

theorem scale_lower (j : t∈Icc 0 r) : 1≤scale r^2*χ t := by
  apply le_of_sq_le_sq _ (mul_nonneg (sq_nonneg _) (χ_pos j.1).le)
  have m : base t≤base r := by unfold base;linarith only [j.2]
  rw [one_pow,mul_pow,←pow_mul,four (j.1.trans j.2)]
  calc
    1=base t*ν t := (mul_inv_cancel₀ (base_pos j.1).ne').symm
    _≤_ := mul_le_mul m (decay_scale j.1) (positive j.1).le (base_pos (j.1.trans j.2)).le

theorem rotation_le (j : t∈Icc 0 r) (b : ℝ) :
    |b*ν t|≤|b*scale r^2| * envelope r t := by
  rw [abs_mul,abs_mul,abs_of_pos (positive j.1),abs_of_nonneg (sq_nonneg (scale r)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    ν t ≤ χ t^2 := decay_scale j.1
    _ ≤ (scale r^2*χ t)*χ t^2 :=
      le_mul_of_one_le_left (sq_nonneg _) (scale_lower j)
    _ = scale r^2*tail t := by unfold tail;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (left_bound j) (sq_nonneg _)

end Passage

end

/-! ## Uniform integral and vanishing tails for the angular variation -/

section
open Spiral Excess
namespace Passage

variable {p : Profile} {c d e x y s t u v R L H A K σ τ q : ℝ}

variable {l r B C ε : ℝ} {f g : Leg} {h : ℝ → ℝ}

def primitive (r t : ℝ) := 2000*(χ (r-t)-χ t)

theorem primitive_d (j : t∈Icc 0 r) : HasDerivAt (primitive r) (envelope r t) t := by
  apply ((((χ_d (sub_nonneg.mpr j.2)).comp t
    ((hasDerivAt_id' t).const_sub r)).sub (χ_d j.1)).const_mul 2000).congr_deriv
  unfold envelope;ring

theorem primitive_le (r s t : ℝ) :
    primitive r t-primitive r s≤2000*(χ s+χ (r-t)) := by
  unfold primitive χ
  linarith only [Real.sqrt_nonneg (1000/(1000+t)),Real.sqrt_nonneg (1000/(1000+(r-s)))]

theorem signed_cost {z : ℝ → ℝ} (j : 0≤s) (k : t≤r) (m : s≤t)
    (c : 0≤C) (d : ∀ x∈Icc s t, ∃ y, HasDerivAt z y x ∧ y≤C*envelope r x) :
    z t-z s≤2000*C*(χ s+χ (r-t)) := by
  have h := Ray.rises (f:=fun x => C*primitive r x-z x) m (by
    intro x g
    obtain ⟨y,l,u⟩ := d x g
    have a := primitive_d (show x∈Icc 0 r from ⟨j.trans g.1,g.2.trans k⟩)
    exact ⟨_,(a.const_mul C).sub l,sub_nonneg.mpr u⟩)
  linarith only [h,mul_le_mul_of_nonneg_left (primitive_le r s t) c]

theorem variation {z : ℝ → ℝ} (j : 0≤s) (k : t≤r) (m : s≤t)
    (c : 0≤C) (d : ∀ x∈Icc s t, ∃ y, HasDerivAt z y x ∧ |y|≤C*envelope r x) :
    |z t-z s|≤2000*C*(χ s+χ (r-t)) := by
  rw [abs_le]
  constructor
  · have h := signed_cost (z:=fun x => -z x) j k m c (by
      intro x g
      obtain ⟨y,l,u⟩ := d x g
      exact ⟨_,l.neg,(neg_le_abs _).trans u⟩)
    linarith only [h]
  exact signed_cost j k m c (fun x g => by
    obtain ⟨y,l,u⟩ := d x g
    exact ⟨y,l,(le_abs_self _).trans u⟩)

end Passage

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.χ_d
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.χ_limit
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.weight
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.rotation_le
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.variation
