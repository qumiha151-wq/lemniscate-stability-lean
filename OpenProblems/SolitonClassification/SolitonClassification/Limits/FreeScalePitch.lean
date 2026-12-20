import SolitonClassification.Limits.SupportExponential

/-! # Eliminate normalization by a dilation of the periodic force orbit -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius

theorem rescaled_size {a b t : ℝ} (z : Pitch.Orbit a b) (u : 0<t) (s : ℝ) :
    size (z.rescale t u) s=t^2*size z (t*s) := by
  apply (sq_eq_sq₀ (size_nn _ _) (mul_nonneg (sq_nonneg _) (size_nn _ _))).mp
  rw [size_sq,z.rescale_S,mul_pow,size_sq];ring

theorem invariant_exponential {δ : ℝ} (d : 0<δ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧
    ∀ {a b L : ℝ} (y : PeriodicSupportProfile a b L), 0<L →
      (¬∃ k, ∀ t, y.k t=k) →
      ∀ o : ℝ, (∀ t, magnitude y t≤magnitude y o) →
      (∀ t, δ*magnitude y o≤magnitude y t) →
      0<a ∧ |b/a| ≤ C*Real.exp (-c*(magnitude y o/√a)) := by
  obtain ⟨c,C,i,j,h⟩ := circuit_exponential_pitch d
  refine ⟨c,C,i,j,fun {a b L} y l v o m s => ?_⟩
  have r := y.dilation_pos l
  let z := Pitch.ofSupport y l v
  let t := (√(√a))⁻¹
  have w : 0<t := by unfold t;positivity
  have sq : t^2=(√a)⁻¹ := by
    unfold t;rw [inv_pow,Real.sq_sqrt (by positivity)]
  have e : t^4*a=1 := by
    rw [show t^4=(t^2)^2 by ring,sq,inv_pow,Real.sq_sqrt r.le,inv_mul_cancel₀ r.ne']
  have peak (x : ℝ) : size (z.rescale t w) x≤size (z.rescale t w) (o/t) := by
    rw [rescaled_size,rescaled_size,mul_div_cancel₀ _ w.ne']
    exact mul_le_mul_of_nonneg_left (m _) (sq_nonneg _)
  let p : Exponential.Circuit := ⟨t^4*a,t^4*b,z.rescale t w,mul_pos (by positivity) r,
    Or.inr e,o/t,peak⟩
  have m' : δ≤p.minimumStress := by
    obtain ⟨u,_,q,_⟩ := p.least_stress
    rw [←q,p.scaled_size,le_div_iff₀ p.Hp]
    change δ*size (z.rescale t w) (o/t)≤size (z.rescale t w) (p.A*u)
    rw [rescaled_size,rescaled_size,mul_div_cancel₀ _ w.ne',mul_left_comm]
    exact mul_le_mul_of_nonneg_left (s _) (sq_nonneg _)
  have f : p.H=magnitude y o/√a := by
    change size (z.rescale t w) (o/t)=_
    rw [rescaled_size,mul_div_cancel₀ _ w.ne',sq,div_eq_inv_mul]
    rfl
  have b' : p.b/p.a=b/a := mul_div_mul_left b a (pow_ne_zero 4 w.ne')
  have g := (h p m').1
  rw [f,b'] at g
  exact ⟨r,g⟩

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.invariant_exponential
