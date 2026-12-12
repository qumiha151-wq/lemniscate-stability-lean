import LengthGrowth.ActualFlow.ReadWeak

/-! The primitive and first variation involve only the first derivative
of the perturbation. Their identities therefore apply on the original
spatial slices before any extension or smoothing. -/

noncomputable section
open MeasureTheory
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

theorem velocity_expand_one {K u : ℝ → ℝ} (hK : ContDiff ℝ 2 K) (hu : ContDiff ℝ 1 u)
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
  have cu' := hu.continuous_deriv le_rfl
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

theorem variation_add_one {u v : ℝ → ℝ} (a : Profile) (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 1 v) (s : ℝ) :
    Quarter.variation a.k (u+v) s = Quarter.variation a.k u s + Quarter.variation a.k v s := by
  have hq : Continuous (deriv (deriv a.k)) := by
    rw [a.k_second]
    exact a.smooth.2.2.1.continuous.sub ((a.smooth.1.continuous.pow 3).div_const 2)
  have hr := hq.add (a.smooth.1.continuous.pow 3)
  have hi : IntervalIntegrable (fun r => (deriv (deriv a.k) r + a.k r^3)*u r) volume 0 s :=
    (hr.mul hu.continuous).intervalIntegrable 0 s
  have hj : IntervalIntegrable (fun r => (deriv (deriv a.k) r + a.k r^3)*v r) volume 0 s :=
    (hr.mul hv.continuous).intervalIntegrable 0 s
  have hd : deriv (u+v) = deriv u + deriv v := funext fun x =>
    ((hu.differentiable one_ne_zero x).hasDerivAt.add
      (hv.differentiable one_ne_zero x).hasDerivAt).deriv
  unfold Quarter.variation
  rw [hd]
  simp only [Pi.add_apply,mul_add]
  rw [intervalIntegral.integral_add hi hj]
  ring

namespace ReadSlice

variable {L : ℝ} {J : Fin 5 → ℝ → ℝ} (h : ReadSlice L J)
include h

theorem one : ContDiff ℝ 1 (J 0) := by
  have hd : deriv (J 0) = J 1 := funext fun x => (h.d₀ x).deriv
  exact contDiff_one_iff_deriv.mpr ⟨fun x => (h.d₀ x).differentiableAt,hd.symm ▸ h.c₁⟩

theorem physical_one (b : ℝ) :
    ContDiff ℝ 1 (physical (stretch L b) (J 0)) :=
  h.one.comp (contDiff_id.div_const _)

theorem excess_one (a : Profile) (b : ℝ) :
    ContDiff ℝ 1 (excess a L b (J 0)) :=
  (contDiff_infty.mp ((truncated_smooth a (L+b)).sub a.smooth.1) 1).add (h.physical_one b)

end ReadSlice

#print axioms velocity_expand_one
#print axioms variation_add_one
#print axioms ReadSlice.one
#print axioms ReadSlice.physical_one
#print axioms ReadSlice.excess_one

end LengthGrowth.RotatingFront.Rows.Join
