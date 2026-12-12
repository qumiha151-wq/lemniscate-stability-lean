import LengthGrowth.ActualFlow.ShortLinearized

/-! Exact nonlinear remainder of the tangential velocity on a quarter arc. -/

noncomputable section
open MeasureTheory
namespace LengthGrowth.RotatingFront.Rows.Join

def gNonlin (K u : ℝ → ℝ) (s : ℝ) : ℝ :=
  -u s * deriv u s + ∫ x in (0:ℝ)..s,
    (deriv u x)^2 - 3 * (K x)^2 * (u x)^2 - 2 * K x * (u x)^3 - (u x)^4 / 2

theorem velocity_expand {K u : ℝ → ℝ} (hK : ContDiff ℝ 2 K) (hu : ContDiff ℝ 2 u)
    (h0 : u 0 = 0) (s : ℝ) :
    Quarter.G (K+u) s = Quarter.G K s + Quarter.variation K u s + gNonlin K u s := by
  have hk : ContDiff ℝ 1 (deriv K) := hK.deriv'
  have dk := hK.differentiable (by norm_num)
  have du := hu.differentiable (by norm_num)
  have e : deriv (K+u) = fun x => deriv K x + deriv u x :=
    funext fun x => ((dk x).hasDerivAt.add (du x).hasDerivAt).deriv
  have ck := hK.continuous
  have cu := hu.continuous
  have ck' := hk.continuous
  have cu' := (show ContDiff ℝ 1 (deriv u) from hu.deriv').continuous
  obtain ⟨dk', ck''⟩ := contDiff_one_iff_deriv.mp hk
  let A (x : ℝ) := (deriv K x)^2 + (1 - (K x)^4)/2
  let N (x : ℝ) := (deriv u x)^2 - 3 * (K x)^2 * (u x)^2 - 2 * K x * (u x)^3 - (u x)^4 / 2
  let D (x : ℝ) := deriv (deriv K) x * u x + deriv K x * deriv u x
  let J (x : ℝ) := (deriv (deriv K) x + (K x)^3) * u x
  have ca : Continuous A := by unfold A; fun_prop
  have cn : Continuous N := by unfold N; fun_prop
  have cd : Continuous D := by unfold D; fun_prop
  have cj : Continuous J := by unfold J; fun_prop
  have d (x : ℝ) : HasDerivAt (fun r => deriv K r * u r) (D x) x :=
    (dk' x).hasDerivAt.mul (du x).hasDerivAt
  have he : (∫ x in (0:ℝ)..s, (deriv (K+u) x)^2 + (1 - ((K+u) x)^4)/2) =
      (∫ x in (0:ℝ)..s, A x) + (∫ x in (0:ℝ)..s, N x) +
        2 * (deriv K s * u s - ∫ x in (0:ℝ)..s, J x) := by
    have de : (∫ x in (0:ℝ)..s, D x) = deriv K s * u s := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => d r)
        (cd.intervalIntegrable 0 s), h0, mul_zero, sub_zero]
    rw [← de, ← intervalIntegral.integral_sub (cd.intervalIntegrable 0 s)
      (cj.intervalIntegrable 0 s), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (ca.intervalIntegrable 0 s) (cn.intervalIntegrable 0 s),
      ← intervalIntegral.integral_add ((ca.intervalIntegrable 0 s).add
        (cn.intervalIntegrable 0 s)) (((cd.intervalIntegrable 0 s).sub
        (cj.intervalIntegrable 0 s)).const_mul 2)]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [e, Pi.add_apply, A, N, D, J]
    ring
  unfold Quarter.G Quarter.variation gNonlin
  rw [he, e, Pi.add_apply]
  unfold A N J
  ring

#print axioms velocity_expand

end LengthGrowth.RotatingFront.Rows.Join
