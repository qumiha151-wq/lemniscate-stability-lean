import SolitonClassification.RotationOddScale

noncomputable section
open Real MeasureTheory Set
namespace ClosedSimilarity.BernAdj.Reflection

def potential (l r : ℝ) (k : ℝ → ℝ) (s : ℝ) :=
  3/2 * symmPart l r k s ^2 + 1/2 * antiPart l r k s ^2

def oddForm (l r : ℝ) (k v : ℝ → ℝ) :=
  ∫ s in l..r,symmPart l r v s ^2 - potential l r k s * antiPart l r k s ^2

def oddMass (l r : ℝ) (k : ℝ → ℝ) :=
  ∫ s in l..r,antiPart l r k s ^2

theorem anti_deriv {l r : ℝ} {k v : ℝ → ℝ}
    (dk : ∀ s, HasDerivAt k (v s) s) (s : ℝ) :
    HasDerivAt (antiPart l r k) (symmPart l r v s) s := by
  have dr := (dk (l+r-s)).comp s ((hasDerivAt_id' s).const_sub (l+r))
  apply (((dk s).sub dr).div_const 2).congr_deriv
  dsimp only [symmPart];ring

variable {a b L l r : ℝ} (z : PeriodicSupportProfile a b L)

/-- Odd part of the similarity equation. -/
theorem odd_equation (s : ℝ) :
    HasDerivAt (symmPart l r z.v) (antiPart l r z.force s -
      potential l r z.k s * antiPart l r z.k s) s := by
  have dv (t : ℝ) : HasDerivAt z.v (z.force t - z.k t^3/2) t := by
    apply (z.dv t).congr_deriv
    dsimp only [PeriodicSupportProfile.force];ring
  apply (symm_deriv (l:=l) (r:=r) dv s).congr_deriv
  dsimp only [antiPart,potential,symmPart]
  ring

/-- Test with the odd curvature. The boundary term vanishes because
curvature takes the same value at both endpoints. -/
theorem odd_test (endpoint : z.k l = z.k r) :
    oddForm l r z.k z.v = -(∫ s in l..r,antiPart l r z.k s * antiPart l r z.force s) := by
  let p := antiPart l r z.k
  let h := symmPart l r z.v
  let g := antiPart l r z.force
  let V := potential l r z.k
  have cp : Continuous p := anti_continuous z.continuous_k
  have ch : Continuous h := symm_continuous z.continuous_v
  have cf : Continuous z.force := (z.continuous_p.const_mul _).sub (z.continuous_q.const_mul _)
  have cg : Continuous g := anti_continuous cf
  have cv : Continuous V :=
    (((symm_continuous z.continuous_k).pow 2).const_mul _).add ((cp.pow 2).const_mul _)
  have d (s : ℝ) : HasDerivAt (fun t => p t*h t)
      (h s^2 - V s*p s^2 + p s*g s) s := by
    have dp : HasDerivAt p (h s) s := anti_deriv z.dk s
    have dh : HasDerivAt h (g s - V s * p s) s := odd_equation z s
    apply (dp.mul dh).congr_deriv
    ring
  have i : IntervalIntegrable (fun s => h s^2 - V s*p s^2) volume l r :=
    ((ch.pow 2).sub (cv.mul (cp.pow 2))).intervalIntegrable ..
  have j : IntervalIntegrable (fun s => p s*g s) volume l r := (cp.mul cg).intervalIntegrable ..
  have step := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_ : s ∈ uIcc l r) => d s) (i.add j)
  have pl : p l = 0 := by simp [p,antiPart,endpoint]
  have pr : p r = 0 := by simp [p,antiPart,endpoint]
  rw [intervalIntegral.integral_add i j,pl,pr,zero_mul,zero_mul,sub_zero] at step
  exact eq_neg_of_add_eq_zero_left step

/-- Only two spectral inequalities are needed to eliminate angular speed.
The lower bound is required only for nonzero odd curvature. -/
theorem no_pitch {θ : ℝ → ℝ} (lr : l ≤ r) (endpoint : z.k l = z.k r)
    (est : OddEstimates a b l r z.k z.force θ)
    (mode : evenVariance l r θ ≤ (0.0839*(r-l))^2 * oddMass l r z.k)
    (gap : 0 < oddMass l r z.k → 45.5 * oddMass l r z.k < (r-l)^2 * oddForm l r z.k z.v) :
    oddMass l r z.k = 0 ∧ b = 0 := by
  obtain ⟨bound,vanish⟩ := est.2.2.2 mode
  have mp : 0 ≤ oddMass l r z.k := intervalIntegral.integral_nonneg lr (fun s _ => sq_nonneg _)
  suffices zero : oddMass l r z.k = 0 from ⟨zero,vanish zero⟩
  by_contra ne
  have large := gap (lt_of_le_of_ne mp (Ne.symm ne))
  have cf : Continuous z.force := (z.continuous_p.const_mul _).sub (z.continuous_q.const_mul _)
  have cs : oddForm l r z.k z.v ^2 ≤ oddMass l r z.k * (∫ s in l..r,antiPart l r z.force s ^2) := by
    rw [odd_test z endpoint,neg_sq]
    exact LowBending.interval_integral_mul_sq_le (anti_continuous z.continuous_k)
      (anti_continuous cf) lr
  have sq := pow_lt_pow_left₀ large (by positivity) (by decide : 2 ≠ 0)
  change (r-l)^4 * (∫ s in l..r,antiPart l r z.force s ^2) ≤ 45.5^2 * oddMass l r z.k at bound
  linarith only [sq,mul_le_mul_of_nonneg_right bound mp,
    mul_le_mul_of_nonneg_left cs (show 0 ≤ (r-l)^4 by positivity)]

end ClosedSimilarity.BernAdj.Reflection
#print axioms ClosedSimilarity.BernAdj.Reflection.no_pitch
