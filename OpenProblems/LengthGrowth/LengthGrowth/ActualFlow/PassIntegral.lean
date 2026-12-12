import LengthGrowth.ActualFlow.ScalePrimitivePull
import LengthGrowth.ActualFlow.JoinTest

/-! Fixed-interval weak testing. A total derivative in the reference
variable removes the extra transport term, with no boundary trace
assumption on the input field. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching


variable {L ω t : ℝ} {f g u v : ℝ → ℝ}

theorem pass_integral (hL : 0 < L) (hf : IntegrableOn f (Ioc 0 L))
    {D d : ℝ → ℝ} (hd : ∀ z, HasDerivAt D (d z) z) (hc : Continuous d)
    (hb : D 1 = D 0) (he : ∀ z, g z = L*f (L*z) + d z) :
    IntegrableOn g (Ioc 0 1) ∧
    (∫ z in Ioc (0:ℝ) 1, g z) = ∫ x in Ioc (0:ℝ) L, f x := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr hf
  have hk : IntervalIntegrable (fun z => f (L*z)) volume 0 1 := by
    simpa only [zero_div,div_self hL.ne'] using hi.comp_mul_left (c := L)
  have hj := hc.intervalIntegrable 0 1 (μ := volume)
  rw [funext he]
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((hk.const_mul L).add hj)
  rw [← intervalIntegral.integral_of_le zero_le_one,← intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_add (f := fun z => L*f (L*z)) (hk.const_mul L) hj,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z) hj,hb,
    sub_self,add_zero,← scaled_integral,mul_one]

namespace Test

def passFlux (φ : Test 1 0) (L ω t : ℝ) (u : ℝ → ℝ) (z : ℝ) :=
  ω/L * (z*(φ.f (t,z)).re*u (L*z))

def passTerm (φ : Test 1 0) (L ω t : ℝ) (u v : ℝ → ℝ) (z : ℝ) :=
  ω/L * (((1:ℝ)*(φ.f (t,z)).re + z*(φ.dx t z).re)*u (L*z) +
    z*(φ.f (t,z)).re*(v (L*z)*(L*1)))

theorem pass_term (φ : Test 1 0) (L ω t : ℝ)
    (hu : ∀ x, HasDerivAt u (v x) x) (hv : Continuous v) :
    (∀ z, HasDerivAt (φ.passFlux L ω t u) (φ.passTerm L ω t u v z) z) ∧
     Continuous (φ.passTerm L ω t u v) ∧
     φ.passFlux L ω t u 1 = φ.passFlux L ω t u 0 := by
  have hf : Continuous (fun z => (φ.f (t,z)).re) :=
    Complex.continuous_re.comp (φ.smooth.continuous.comp (continuous_const.prodMk continuous_id))
  have hx : Continuous (fun z => (φ.dx t z).re) := Complex.continuous_re.comp (φ.dx_cont.uncurry_left t)
  have hc : Continuous u := continuous_iff_continuousAt.mpr (fun x => (hu x).continuousAt)
  refine ⟨?_,?_,?_⟩
  · intro z
    have hr : HasDerivAt (fun y => (φ.f (t,y)).re) (φ.dx t z).re z :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt z (φ.dx_deriv t z)
    exact (((hasDerivAt_id' z).mul hr).mul
      ((hu (L*z)).comp z ((hasDerivAt_id' z).const_mul L))).const_mul (ω/L)
  · unfold passTerm
    have hf' : Continuous (fun z => u (L*z)) := hc.comp (continuous_const.mul continuous_id)
    have hv' : Continuous (fun z => v (L*z)) := hv.comp (continuous_const.mul continuous_id)
    fun_prop
  · have h₁ : φ.f (t,1) = 0 := (φ.off t 1 (.inr (.inr (.inr (by simp [lengthAt]))))).1
    simp [passFlux,h₁]

end Test

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.pass_integral
#print axioms LengthGrowth.RotatingFront.Rows.Join.Test.pass_term
