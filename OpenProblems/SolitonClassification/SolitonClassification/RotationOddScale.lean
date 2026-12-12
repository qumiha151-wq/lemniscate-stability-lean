import SolitonClassification.RotationPitch

noncomputable section
open Real MeasureTheory Set
namespace ClosedSimilarity.BernAdj.Reflection

def evenVariance (l r : ℝ) (θ : ℝ → ℝ) :=
  (∫ s in l..r,symmPart l r θ s ^ 2) - (∫ s in l..r,symmPart l r θ s)^2/(r-l)

/-- Reflection bound in original arclength. The conditional conclusion
uses only a bound on the even angle variance and its derivative. -/
def OddEstimates (a b l r : ℝ) (k f θ : ℝ → ℝ) : Prop :=
  let d := r-l
  let M := evenVariance l r θ
  let Y := ∫ s in l..r,antiPart l r f s ^ 2
  let K := ∫ s in l..r,antiPart l r k s ^ 2
  (∀ s,HasDerivAt (symmPart l r θ) (antiPart l r k s) s) ∧
    Y ≤ (2.71*a*d/2)^2 * M ∧ (M = 0 → b = 0) ∧
    (M ≤ (0.0839*d)^2 * K → d^4*Y ≤ 45.5^2 * K ∧ (K = 0 → b = 0))

theorem symm_deriv {l r : ℝ} {θ k : ℝ → ℝ}
    (dθ : ∀ s, HasDerivAt θ (k s) s) (s : ℝ) :
    HasDerivAt (symmPart l r θ) (antiPart l r k s) s := by
  have dr := (dθ (l+r-s)).comp s ((hasDerivAt_id' s).const_sub (l+r))
  apply (((dθ s).add dr).div_const 2).congr_deriv
  dsimp only [antiPart];ring

private theorem scale_bound {a d M Y K : ℝ} (dp : 0 < d) (ap : 0 < a)
    (scale : a*d^4 ≤ 400) (kp : 0 ≤ K)
    (force : Y ≤ (2.71*a*d/2)^2 * M) (mode : M ≤ (0.0839*d)^2 * K) :
    d^4*Y ≤ 45.5^2 * K := by
  have c := pow_le_pow_left₀ (show 0 ≤ a*d^4 by positivity) scale 2
  have b := force.trans (mul_le_mul_of_nonneg_left mode (sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ d^4 by positivity),
    mul_le_mul_of_nonneg_right c kp,kp]

theorem odd_estimates {a b L l r : ℝ} (z : PeriodicSupportProfile a b L)
    {θ : ℝ → ℝ} (dθ : ∀ s, HasDerivAt θ (z.k s) s)
    (pl : z.p l = 0) (ql : z.q l = 0) (pr : z.p r = 0) (qr : z.q r = 0)
    (core : ReturnEstimates a b l r z.k z.force z.p z.q) :
    OddEstimates a b l r z.k z.force θ := by
  obtain ⟨ha,dp,_,torque,_,_,scale,upper,_,qlow,ratio⟩ := core
  have lr := (sub_pos.mp dp).le
  have qp := (show 0 < 0.0695^2 * (r-l)^3 by positivity).trans qlow
  have tri := support_variance z dθ lr pl ql pr qr
  have ep : (r-l)^2/4 * (∫ s in l..r,symmPart l r θ s ^2) -
        (r-l)/4 * (∫ s in l..r,symmPart l r θ s)^2 = (r-l)^2/4 * evenVariance l r θ := by
    unfold evenVariance
    field_simp
  rw [ep] at tri
  have bal := pitch_bound lr z.continuous_p z.continuous_q (a:=a) (b:=b) (fun s => rfl)
    torque qp ratio tri
  have bound : (∫ s in l..r,antiPart l r z.force s ^ 2) ≤
      (2.71*a*(r-l)/2)^2 * evenVariance l r θ := by
    exact bal.1.trans_eq (by ring)
  have vanish (zero : evenVariance l r θ = 0) : b = 0 := bal.2 (by rw [zero,mul_zero])
  refine ⟨symm_deriv dθ,bound,vanish,?_⟩
  intro mode
  have kp : 0 ≤ ∫ s in l..r,antiPart l r z.k s ^ 2 :=
    intervalIntegral.integral_nonneg lr (fun s _ => sq_nonneg _)
  refine ⟨scale_bound dp ha (scale.trans upper.le) kp bound mode,?_⟩
  intro zero
  have yp : 0 ≤ ∫ s in l..r,antiPart l r z.force s ^ 2 :=
    intervalIntegral.integral_nonneg lr (fun s _ => sq_nonneg _)
  have mp := nonneg_of_mul_nonneg_right (yp.trans bound)
    (show 0 < (2.71*a*(r-l)/2)^2 by positivity)
  apply vanish
  rw [zero,mul_zero] at mode
  exact le_antisymm mode mp

end ClosedSimilarity.BernAdj.Reflection
#print axioms ClosedSimilarity.BernAdj.Reflection.odd_estimates
