import LengthGrowth.LongChords.MaterialProjection

/-! # Periodic primitives for the three oscillator moments -/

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

namespace Modes
variable {H : ℝ → ℝ → ℝ}

structure Centered (H : ℝ → ℝ → ℝ) where
  Q : ℝ → ℝ
  primitive : ∀ t,HasDerivAt Q (H (orbit t) (momentum t)) t
  loop : Function.Periodic Q period
  ct : Continuous (Function.uncurry H)

theorem Centered.cap (a : Centered H) :
    ∃ B : ℝ,0≤B ∧ (∀ t, |a.Q t|≤B) ∧ (∀ t,|H (orbit t) (momentum t)|≤B) := by
  have k := continuous_iff_continuousAt.mpr (fun t => (a.primitive t).continuousAt)
  have c : Continuous momentum := continuous_iff_continuousAt.mpr (fun t => (deriv_momentum t).continuousAt)
  have q : Continuous (fun t => H (orbit t) (momentum t)) := a.ct.comp (cont.prodMk c)
  obtain ⟨B,h⟩ := range_bound k a.loop
  obtain ⟨D,f⟩ := range_bound q (fun t => by simp only [periodic t,vel_periodic t])
  exact ⟨max B D,(abs_nonneg _).trans ((h 0).trans (le_max_left _ _)),
    fun t => (h t).trans (le_max_left _ _),fun t => (f t).trans (le_max_right _ _)⟩

def first (x _ : ℝ) := x^2/2-mean
def even (x _ : ℝ) := (x^2/2)^2-1/3
def mixed (x w : ℝ) := (x^2/2)*w
def axial : Centered first where
  Q := prim (centred orbit mean)
  primitive := prime cycle.continuous
  loop := cycle.periodic
  ct := by unfold first Function.uncurry;fun_prop

def square : Centered even where
  Q := fun t => -(orbit t*momentum t)/3
  primitive := by
    intro t
    convert! (((deriv_orbit t).mul (deriv_momentum t)).neg.div_const 3) using 1
    unfold even
    linear_combination (1/3)*level t
  loop := fun t => by simp only [periodic t,vel_periodic t]
  ct := by unfold even Function.uncurry;fun_prop

def cross : Centered mixed where
  Q := fun t => orbit t^3/6
  primitive := by
    intro t
    convert! ((deriv_orbit t).pow 3).div_const 6 using 1
    unfold mixed
    norm_num
    ring
  loop := fun t => by simp only [periodic t]
  ct := by unfold mixed Function.uncurry;fun_prop
end Modes
end Rotor
end Oscillation
end Recovery

end

/-! ## Oscillator primitives on an arbitrary subarc -/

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

namespace Modes
variable {H : ℝ → ℝ → ℝ}

variable {B K : ℝ} (z₁ : State T ε)
def signal (H : ℝ → ℝ → ℝ) (x : ℝ) := H (z₁.mark x) (z₁.rate x)

theorem signal_ct (a : Centered H) : Continuous (signal z₁ H) :=
  a.ct.comp (z₁.cm.prodMk z₁.cv)
theorem primitive (a : Centered H) (q : ∀ t,|a.Q t|≤B) (x) :
    |∫ y in 0..x, ε*z₁.frequency y*signal z₁ H y|≤ε*(2*B) := by
  obtain ⟨φ,f,k,g,_⟩ := z₁.phase
  have d (y) : HasDerivAt (fun y => ε*a.Q (φ y)) (ε*z₁.frequency y*signal z₁ H y) y := by
    rw [signal,k,g,mul_assoc,mul_comm (z₁.frequency y)]
    exact (((a.primitive _).comp y (f y)).const_mul ε)
  have i : Continuous (fun y => ε*z₁.frequency y*signal z₁ H y) :=
    (continuous_const.mul z₁.cf).mul (signal_ct z₁ a)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => d y) (i.intervalIntegrable _ _)]
  rw [←mul_sub,abs_mul,abs_of_pos z₁.scale]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (by linarith only [q (φ x),q (φ 0)])) z₁.scale.le
end Modes
end Rotor
end Oscillation
end Recovery

end

/-! ## Uniform remainder in arclength -/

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

namespace Modes
variable {H : ℝ → ℝ → ℝ}

variable {B K : ℝ} (z₁ : State T ε)
theorem estimate (a : Centered H) (q : ∀ t,|a.Q t|≤B)
    (l : ∀ t,|H (orbit t) (momentum t)|≤B) (b : 0≤B)
    (o : Bounds C) (k : ∀ t,1/z₁.root t≤C) (r : T≤K) (i : x∈Icc 0 T) :
    |∫ y in 0..x,z₁.root y*signal z₁ H y|≤
      ε*(2*B+C^3*B*√(K*z₁.loss)) := by
  have e := z₁.scale
  have v := zero_lt_one.trans_le o.basic
  have p := signal_ct z₁ a
  have h := z₁.cr.mul p
  have d := (continuous_const (y:=ε) |>.mul z₁.cf).mul p
  have u : Continuous (fun y => z₁.root y*signal z₁ H y-ε*z₁.frequency y*signal z₁ H y) := h.sub d
  have j : Continuous (fun y => ε*C^3*B*|z₁.force y|) := continuous_const.mul z₁.cont.abs
  have t : |∫ y in 0..x, z₁.root y*signal z₁ H y-ε*z₁.frequency y*signal z₁ H y|≤
      ε*C^3*B*√(K*z₁.loss) := by
    apply (intervalIntegral.abs_integral_le_integral_abs i.1).trans
    apply le_trans (intervalIntegral.integral_mono_on i.1 (u.abs.intervalIntegrable _ _)
      (j.intervalIntegrable _ _) ?_)
    · rw [intervalIntegral.integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ (z₁.f_bound r)
      exact intervalIntegral.integral_mono_interval le_rfl i.1 i.2
        (Eventually.of_forall fun _ => abs_nonneg _) (z₁.cont.abs.intervalIntegrable _ _)
    intro y _
    obtain ⟨φ,_,f,g,_⟩ := z₁.phase
    rw [←sub_mul,abs_mul]
    have m : |signal z₁ H y|≤B := by rw [signal,f,g];exact l _
    exact (mul_le_mul (z₁.pointwise o k y) m (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [intervalIntegral.integral_sub (f:=fun y => z₁.root y*signal z₁ H y)
    (g:=fun y => ε*z₁.frequency y*signal z₁ H y)
    (h.intervalIntegrable _ _) (d.intervalIntegrable _ _)] at t
  exact (abs_le.mpr (by
    obtain ⟨t₁,t₂⟩ := abs_le.mp t
    obtain ⟨g₁,g₂⟩ := abs_le.mp (primitive z₁ a q x)
    constructor <;> linarith only [t₁,t₂,g₁,g₂]))
end Modes
end Rotor
end Oscillation
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Modes.Centered.cap
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Modes.axial
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Modes.square
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Modes.cross
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Modes.signal_ct
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Modes.primitive
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Modes.estimate
