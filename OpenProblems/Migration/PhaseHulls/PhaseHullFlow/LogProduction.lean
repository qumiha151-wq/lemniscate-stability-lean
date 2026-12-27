import PhaseHullFlow.ContactCost

/-! # Integrated entropy and its lower differential bound -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

namespace Law
variable (i : Law P a b M β c G D N X U V W)
include i

theorem log_parts (p : 0<ε) (j : t∈G) (a : ∀ x∈uIcc 0 P,X t x≤k) :
    pair P (fun x => probe k ε (X t x)) (V t)=
      β*pair P (deriv (fun x => W t x*probe k ε (X t x))) (fun x => W t x*U t x) := by
  obtain ⟨h,y,_⟩ := i.coefficient t j
  have l := (h.1.fun_mul (probe_ac p (i.toStrip.xac j) a))
  have b := i.ac t j
  have m := parts l (by rw [i.path.loop t j,y]) (h.1.fun_mul b) (by rw [i.loop t j,y])
    (u:=deriv (fun x => W t x*U t x)) (Eventually.of_forall (fun _ _ => rfl))
  rw [m]
  unfold pair
  rw [←intervalIntegral.integral_neg,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [i.equation _ j,h.1.ae_differentiableAt,b.ae_differentiableAt] with x C A B z
  have d := uIoc_subset_uIcc z
  rw [C z,((A d).hasDerivAt.fun_mul (B d).hasDerivAt).deriv]
  ring

end Law

theorem rise_ineq (h : 0<c) (l : c≤w) (u x y : ℝ) :
    (c^2*(x*u)^2-y^2)/2 ≤ (y*x+w*(x^2*u))*(w*u) := by
  have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.le l 2) (sq_nonneg (x*u))
  nlinarith only [a,sq_nonneg (y+w*x*u)]

theorem probe_deriv (p : 0<ε) (h : f x≤k) (i : HasDerivAt f u x) :
    HasDerivAt (fun x => probe k ε (f x)) (probe k ε (f x)^2*u) x := by
  apply ((i.const_sub (k+ε)).fun_inv (room_pos p h).ne').congr_deriv
  unfold probe room
  rw [inv_pow,div_eq_mul_inv,neg_neg,mul_comm]

end

/-! ## Lower bound for logarithmic production -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

namespace Law
variable (i : Law P a b M β c G D N X U V W)
include i

theorem production (p : 0<ε) (j : t∈G) (a : ∀ x∈uIcc 0 P,X t x≤k) :
    β/2*(c^2*normSq P (riseLog k ε (X t) (U t))-M*D t) ≤
      pair P (fun x => probe k ε (X t x)) (V t) := by
  obtain ⟨h,_,m⟩ := i.coefficient t j
  have l := i.toStrip.xac j
  have b := i.ac t j
  have w := ((h.1.fun_mul (probe_ac p l a)).intervalIntegrable_deriv).mul_continuousOn
    (h.1.fun_mul b).continuousOn
  have r := (rise_sq p a l b).2.const_mul (c^2)
  have d := (r.sub h.2).div_const 2
  have u : ∀ᵐ x,x∈uIoc 0 P →
      (c^2*(riseLog k ε (X t) (U t) x)^2-deriv (W t) x^2)/2 ≤
      deriv (fun y => W t y*probe k ε (X t y)) x*(W t x*U t x) := by
    filter_upwards [i.slope t j,l.ae_differentiableAt,h.1.ae_differentiableAt] with x z A B e
    have B' := uIoc_subset_uIcc e
    have D' := probe_deriv p (a _ B') (A B').hasDerivAt
    rw [((B B').hasDerivAt.fun_mul D').deriv,z e]
    exact rise_ineq i.lower (i.elliptic _ j x (by simpa [uIcc_of_le i.pos.le] using B')) _ _ _
  have H := compare i.pos d w u
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub r h.2,
    intervalIntegral.integral_const_mul] at H
  rw [i.log_parts p j a]
  have S := mul_le_mul_of_nonneg_left H i.constant.le
  have C := mul_le_mul_of_nonneg_left m i.constant.le
  unfold normSq at *
  unfold pair
  linarith only [C,S]
end Law

end

/-! ## Differentiating the integrated logarithm on the set of regular times -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

def entropy (P k ε : ℝ) (X : ℝ → ℝ → ℝ) := over P (fun t x => costLog k ε (X t x))

theorem log_day (i : Law P a b M β c G D N X U V W) (p : 0<ε)
    (A : ∀ t∈G,∀ x∈uIcc 0 P,X t x≤k) :
    exactDay a b G (entropy P k ε X)
      (fun t => pair P (fun x => probe k ε (X t x)) (V t)) := by
  have H := i.pos
  have l (t) (j : t∈G) := (log_ac p (i.toStrip.xac j) (A t j)).continuousOn.intervalIntegrable
    (μ:=volume)
  apply linear_support i.clock H i.path (L:=1+P*(ε⁻¹)^2) (le_add_of_nonneg_right (by positivity))
  intro s j
  have Q := Sq.of_cont (probe_ac p (i.toStrip.xac j) (A s j)).continuousOn
  refine ⟨_,Q,?_,rfl,?_⟩
  · apply le_trans (b:=∫ _ in (0:ℝ)..P,(ε⁻¹)^2)
    · apply intervalIntegral.integral_mono_on H.le Q.2 intervalIntegrable_const
      intro x h
      have m := A _ j x (by rwa [uIcc_of_le H.le])
      exact pow_le_pow_left₀ (inv_nonneg.mpr (room_pos p m).le) (inv_anti₀ p (room_ge m)) 2
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    exact (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (i.clock.pos s))
  intro t h
  rw [pair_change Q (Sq.of_cont (i.toStrip.xac h).continuousOn)
    (Sq.of_cont (i.toStrip.xac j).continuousOn)]
  unfold pair entropy over
  rw [←intervalIntegral.integral_sub (l _ h) (l _ j)]
  refine intervalIntegral.integral_mono_on H.le
    (Q.prod (Sq.of_cont ((i.toStrip.xac h).fun_sub (i.toStrip.xac j)).continuousOn))
    ((l _ h).sub (l _ j)) ?_
  intro x d
  have y : x∈uIcc 0 P := by rwa [uIcc_of_le H.le]
  exact log_support p (A s j x y) (A t h x y)

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Law.log_parts
#print axioms MigrationGeometry.PhaseHulls.probe_deriv
#print axioms MigrationGeometry.PhaseHulls.Law.production
#print axioms MigrationGeometry.PhaseHulls.log_day
