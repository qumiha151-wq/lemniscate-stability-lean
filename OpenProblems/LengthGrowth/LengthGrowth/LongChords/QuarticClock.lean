import LengthGrowth.LongChords.FiniteFrame
import LengthGrowth.OscillatorPhase

/-! # The quartic oscillator and its angular clock -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Oscillation
open Planar
variable {β T P₀ : ℝ} {U₀ : ℝ → ℝ}
namespace Rotor
open OscillatorMean
variable {r φ v₀ ν p : ℝ → ℝ}

def radicand (x : ℝ) := √(2+x^2)
def height (θ : ℝ) := √2*cos θ
def weight (θ : ℝ) := 2/radicand (height θ)
def arc (θ : ℝ) := ∫ t in 0..θ,weight t
def period := arc (2*π)
theorem rpos (x) : 0<radicand x := by unfold radicand;positivity
theorem rsq (x) : radicand x^2=2+x^2 := Real.sq_sqrt (by positivity)

theorem hp : Function.Periodic height (2*π) :=
  fun x => congrArg (√2*·) (Real.cos_periodic x)
theorem wp : Function.Periodic weight (2*π) := fun x => by simp only [weight,hp x]
theorem height_cont : Continuous height := continuous_const.mul Real.continuous_cos
theorem rcont : Continuous radicand := (continuous_const.add (continuous_id'.pow 2)).sqrt
theorem wcont : Continuous weight :=
  continuous_const.div (rcont.comp height_cont) fun _ => (rpos _).ne'
theorem wpos (x) : 0<weight x := div_pos (by norm_num) (rpos _)
theorem darc (x) : HasDerivAt arc (weight x) x := primitive_derivative wcont x
theorem rise : StrictMono arc := strictMono_of_hasDerivAt_pos darc wpos
theorem azero : arc 0=0 := by simp [arc]
theorem length : 0<period := azero ▸ rise (show (0:ℝ)<2*π by positivity)

def clock : ℝ ≃o ℝ := by
  have k : IntervalIntegrable weight volume 0 (2*π) := wcont.intervalIntegrable 0 (2*π)
  have c : Continuous arc := continuous_iff_continuousAt.mpr fun t => (darc t).continuousAt
  have a := wp.tendsto_atTop_intervalIntegral_of_pos' k wpos (by positivity)
  have b := wp.tendsto_atBot_intervalIntegral_of_pos' k wpos (by positivity)
  exact rise.orderIsoOfSurjective arc (c.surjective a b)
theorem clock_apply (x : ℝ) : clock x=arc x := rfl
def angle (x : ℝ) := clock.symm x
theorem left (x) : angle (arc x)=x := clock.symm_apply_apply x
theorem right (x) : arc (angle x)=x := clock.apply_symm_apply x
theorem ang0 : angle 0=0 := by simpa only [azero] using left 0

end Rotor
end Oscillation
end Recovery

end

/-! ## Full turns of the angular and normalized oscillator phases -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Oscillation
open Planar
variable {β T P₀ : ℝ} {U₀ : ℝ → ℝ}
namespace Rotor
open OscillatorMean
variable {r φ v₀ ν p : ℝ → ℝ}

theorem shift (x) (n : ℤ) : arc (x+n*(2*π))=arc x+n*period := by
  have e := wp.intervalIntegral_add_zsmul_eq n x (fun _ _ => wcont.intervalIntegrable _ _)
  rw [wp.intervalIntegral_add_eq x 0,zero_add,zsmul_eq_mul,zsmul_eq_mul,
    by_prim wcont] at e
  exact sub_eq_iff_eq_add'.mp (show arc (x+n*(2*π))-arc x=n*period from e)

theorem turn (x) : angle (x+period)=angle x+2*π := by
  apply rise.injective
  simpa only [Int.cast_one,one_mul,right] using
    (right (x+period)).trans (by simpa only [Int.cast_one,one_mul,right] using (shift (angle x) 1).symm :
      x+period=arc (angle x+2*π))

def orbit (x : ℝ) := height (angle x)
def momentum (x : ℝ) := -√2*sin (angle x)*radicand (orbit x)/2
theorem o0 : orbit 0=√2 := by simp [orbit,height,ang0]
theorem m0 : momentum 0=0 := by simp [momentum,ang0]
theorem periodic : Function.Periodic orbit period := by
  intro x
  rw [orbit,turn,hp]
  rfl
theorem vel_periodic : Function.Periodic momentum period := fun x => by
  simp only [momentum,turn,Real.sin_periodic _,periodic _]

theorem diff_angle (x) : HasDerivAt angle (radicand (orbit x)/2) x := by
  have c : Continuous angle := clock.symm.continuous
  have e : HasDerivAt angle (weight (angle x))⁻¹ x :=
    HasDerivAt.of_local_left_inverse c.continuousAt (darc (angle x))
      (wpos _).ne' (Eventually.of_forall right)
  rw [weight,inv_div] at e
  exact e

theorem deriv_orbit (x) : HasDerivAt orbit (momentum x) x := by
  convert! (diff_angle x).cos.const_mul (√2) using 1
  unfold momentum
  ring

end Rotor
end Oscillation
end Recovery

end

/-! ## The canonical oscillator solves the prescribed quartic equation -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Oscillation
open Planar
variable {β T P₀ : ℝ} {U₀ : ℝ → ℝ}
namespace Rotor
open OscillatorMean
variable {r φ v₀ ν p : ℝ → ℝ}

theorem dr (x) : HasDerivAt radicand (x/radicand x) x := by
  have u : 2+x^2≠0 := by positivity
  convert! (((hasDerivAt_id' x).pow 2).const_add 2).sqrt u using 1
  norm_num
  unfold radicand
  ring

theorem rsin (x) : 2*sin (angle x)^2=2-orbit x^2 := by
  unfold orbit height
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  linarith only [Real.sin_sq_add_cos_sq (angle x)]

theorem level (x) : (orbit x^2/2)^2+momentum x^2=1 := by
  unfold momentum
  rw [div_pow,div_pow,mul_pow,mul_pow,neg_sq,Real.sq_sqrt (by norm_num),rsin,rsq]
  ring

theorem deriv_momentum (x) : HasDerivAt momentum (-(orbit x)^3/2) x := by
  have h := ((((diff_angle x).sin.const_mul (-√2)).mul
    ((dr (orbit x)).comp x (deriv_orbit x))).div_const 2)
  convert! h using 1
  have z := rpos (orbit x)
  change _=((-√2*(cos (angle x)*(radicand (orbit x)/2)))*radicand (orbit x)+
    (-√2*sin (angle x))*(orbit x/radicand (orbit x)*momentum x))/2
  rw [show -√2*(cos (angle x)*(radicand (orbit x)/2))= -orbit x*(radicand (orbit x)/2) by
    rw [←mul_assoc,neg_mul];rfl]
  rw [show -√2*sin (angle x)*(orbit x/radicand (orbit x)*momentum x)=
    sin (angle x)^2*orbit x by
    unfold momentum
    field_simp
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    ring]
  linarith only [congrArg (· * orbit x) (rsin x),congrArg (· * orbit x) (rsq (orbit x))]

end Rotor
end Oscillation
end Recovery

end

/-! ## Positive mean and bounded periodic corrector -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Oscillation
open Planar
variable {β T P₀ : ℝ} {U₀ : ℝ → ℝ}
namespace Rotor
open OscillatorMean
variable {r φ v₀ ν p : ℝ → ℝ}

def mean := (∫ x in 0..period,orbit x^2/2)/period

theorem cont : Continuous orbit := continuous_iff_continuousAt.mpr fun t => (deriv_orbit t).continuousAt

theorem cycle : Orbit period mean orbit := by
  have i := length
  refine ⟨length,div_pos ?_ i,cont,periodic,(mul_div_cancel₀ _ i.ne').symm⟩
  apply intervalIntegral.integral_pos (f:=fun x => orbit x^2/2) i ((cont.pow 2).div_const _).continuousOn
    (fun x _ => by positivity)
  exact ⟨0,left_mem_Icc.mpr i.le,by rw [o0];positivity⟩

theorem range_bound (cf : Continuous f) (pf : Function.Periodic f period) :
    ∃ C : ℝ,∀ x,|f x|≤C := by
  obtain ⟨C,k⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=period)).exists_bound_of_continuousOn cf.continuousOn
  refine ⟨C,fun x => ?_⟩
  obtain ⟨n,j,_⟩ := existsUnique_sub_zsmul_mem_Ico length x 0
  rw [zero_add] at j
  simpa only [Real.norm_eq_abs,pf.sub_zsmul_eq] using k _ (Ico_subset_Icc_self j)

structure Bounds (C : ℝ) : Prop where
  basic : 1≤C
  height : ∀ x,|orbit x|≤C
  speed : ∀ x,|momentum x|≤C
  avg : ∀ x,|centred orbit mean x|≤C
  primitive : ∀ x,|prim (centred orbit mean) x|≤C

theorem bounded : ∃ C₀,∀ C : ℝ,C₀≤C → Bounds C := by
  obtain ⟨h,a⟩ := range_bound cont periodic
  obtain ⟨v,b⟩ := range_bound (continuous_iff_continuousAt.mpr
    (fun x => (deriv_momentum x).continuousAt)) vel_periodic
  obtain ⟨w,d⟩ := range_bound cycle.continuous
    (show Function.Periodic (centred orbit mean) period from fun x => by simp only [centred,periodic x])
  obtain ⟨r,e⟩ := range_bound (prim_cont cycle.continuous) cycle.periodic
  refine ⟨max 1 (max h (max v (max w r))),fun C i => ?_⟩
  simp only [max_le_iff] at i
  exact ⟨i.1,fun x => (a x).trans i.2.1,fun x => (b x).trans i.2.2.1,
    fun x => (d x).trans i.2.2.2.1,fun x => (e x).trans i.2.2.2.2⟩

end Rotor
end Oscillation
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.length
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.left
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.right
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.shift
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.deriv_orbit
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.deriv_momentum
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.level
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.cycle
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.bounded
