import SolitonClassification.Limits.LoadDistance

/-! # Choosing the scale of the force window -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius Profile

structure LoadScale (p : Parameters) (ε μ r c : ℝ) : Prop where
  pos : 0<c
  normal : c^3*r=4/5
  one : 1 ≤ μ*r/c
  speed : c^4*(μ*r/c) ≤ p.d
  small : c^4*scaleBound ≤ p.d
  near : 8*p.T*μ ≤ ε
  flat : 8*p.T*μ*scaleBound ≤ 1/20
  far : 0<r
  width : 0<μ

theorem choose_scale (p : Parameters) {ε : ℝ} (e : 0<ε) :
    ∃ μ>0, ∃ R>0, ∀ r≥R, ∃ c, LoadScale p ε μ r c := by
  have l := p.tp
  have b : 0 < scaleBound := zero_lt_one.trans_le scale_large
  let μ := min p.d (min (ε/(8*p.T)) ((1/20)/(8*p.T*scaleBound)))
  have j : 0<μ := by have := p.dp;unfold μ;positivity
  have m : μ ≤ p.d := min_le_left _ _
  have q : μ ≤ ε/(8*p.T) := (min_le_right _ _).trans (min_le_left _ _)
  have u : μ ≤ (1/20)/(8*p.T*scaleBound) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨μ,j,max 1 (max (1/μ) (scaleBound/p.d)),by positivity,fun r hr => ?_⟩
  obtain ⟨h,hm,hs⟩ := (show 1 ≤ r ∧ 1/μ ≤ r ∧ scaleBound/p.d ≤ r by
    simpa only [max_le_iff] using hr)
  have rp := zero_lt_one.trans_le h
  obtain ⟨c,t,g⟩ := Radius.normalize (show 0 < (5*r/4)^2 by positivity)
  have sc : c^3*r=4/5 := by
    have y : (c^3*r)^2=(4/5:ℝ)^2 := by linarith
    exact (sq_eq_sq₀ (by positivity) (by norm_num)).mp y
  have v : c≤1 := by
    by_contra! f
    have a : 1<c^3 := one_lt_pow₀ f (by decide)
    linarith [le_mul_of_one_le_right (show 0 ≤ c^3 by positivity) h]
  refine ⟨c,t,sc,?_,?_,?_,?_,?_,rp,j⟩
  · rw [le_div_iff₀ t,one_mul,mul_comm μ]
    exact v.trans ((div_le_iff₀ j).mp hm)
  · rw [show c^4*(μ*r/c)=c^3*r*μ by field_simp,sc]
    linarith
  · have k : c^4*r ≤ 1 := by rw [show c^4*r=c*(c^3*r) by ring,sc];linarith
    apply le_of_mul_le_mul_right _ rp
    linarith [mul_le_mul_of_nonneg_right k b.le,(div_le_iff₀ p.dp).mp hs]
  · linarith [(le_div_iff₀ (by positivity : 0<8*p.T)).mp q]
  · linarith [(le_div_iff₀ (by positivity : 0<8*p.T*scaleBound)).mp u]

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.choose_scale
