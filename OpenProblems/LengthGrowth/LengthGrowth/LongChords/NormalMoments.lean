import LengthGrowth.LongChords.MovingTests

/-! # Recovery of the length density and the normal moments -/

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
namespace Frenet
variable {K : ℝ}

open Oscillation Oscillation.Rotor Oscillation.Rotor.Modes
namespace Axis
variable {B : ℝ} {H : ℝ → ℝ → ℝ} (w : Axis c K ε m)

open Average
theorem root_hi (x) : w.root x≤√(√(K^2+K^2)) := by
  apply Real.sqrt_le_sqrt
  apply Real.sqrt_le_sqrt
  exact add_le_add (sq_le_sq.mpr ((w.ebd x).trans (le_abs_self _)))
    (sq_le_sq.mpr ((w.boundP x).trans (le_abs_self _)))

theorem mode_cap (a : Centered H) (l : ∀ t,|H (orbit t) (momentum t)|≤B) (b : 0≤B) :
    norm₁ (w.oscillation H)≤K*(√(√(K^2+K^2))*B) := by
  have p : Continuous (fun x => w.g x*(√(√(K^2+K^2))*B)) := w.cg.mul continuous_const
  apply le_trans (b:=(∫ x in (0:ℝ)..1,w.g x*(√(√(K^2+K^2))*B)))
  · apply intervalIntegral.integral_mono_on zero_le_one
      ((w.oscillation_ct a).abs.intervalIntegrable _ _) (p.intervalIntegrable _ _)
    intro x _
    simp only [oscillation,abs_mul,abs_of_pos (w.pg' x),abs_of_pos (w.root_pos x),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (w.root_hi x) (w.amplitude l x)
      (abs_nonneg _) (by positivity)) (w.pg' x).le
  rw [intervalIntegral.integral_mul_const]
  exact mul_le_mul_of_nonneg_right w.length (by positivity)
end Axis
end Frenet
end Recovery

end

/-! ## Centered modes on every bounded-loss sequence of slices -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frenet
variable {K : ℝ}

open Average Oscillation.Rotor Oscillation.Rotor.Modes
variable {e₁ m₁ : ℕ → ℝ} {W₁ W₂ : ℝ → ℝ} {w z₀ : ∀ n,Axis c K (e₁ n) (m₁ n)}

theorem mode_law (w : ∀ n,Axis c K (e₁ n) (m₁ n))
    (o : Bounds C) (k : 1/√c≤C) (hi : Tendsto e₁ atTop (𝓝 0))
    (l : ∀ n,(w n).cost≤D) {H : ℝ → ℝ → ℝ} (a : Centered H) :
    Law (fun n => (w n).oscillation H) (fun _ => 0) := by
  obtain ⟨B,b,q,d⟩ := a.cap
  have p := (w 0).nonneg
  have g := zero_lt_one.trans_le o.basic
  have y : Tendsto (fun n => e₁ n*(2*B+C^3*B*√(K*D))) atTop (𝓝 0) := by
    simpa only [zero_mul] using hi.mul_const (2*B+C^3*B*√(K*D))
  apply of_prim (fun n => (w n).oscillation_ct a) (fun n => (w n).mode_cap a d b) y
  intro n x i
  apply ((w n).small_arc a q d b o k i).trans
  exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (l n) p))
      (by positivity))) (w n).scale.le
end Frenet
end Recovery

end

/-! ## The limiting length density -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frenet
variable {K : ℝ}

open Average Oscillation.Rotor Oscillation.Rotor.Modes
variable {e₁ m₁ : ℕ → ℝ} {W₁ W₂ : ℝ → ℝ} {w z₀ : ∀ n,Axis c K (e₁ n) (m₁ n)}

variable {R₀ : ℝ → ℝ}
structure Slices (w : ∀ n,Axis c K (e₁ n) (m₁ n)) (m : ℝ) (R₀ : ℝ → ℝ) : Prop where
  mass : Tendsto m₁ atTop (𝓝 m)
  root : Slow (fun n => (w n).root) R₀
  positive : ∀ x,0<R₀ x
  high : Tendsto e₁ atTop (𝓝 0)
  zero : ∀ {H : ℝ → ℝ → ℝ},Centered H →
    Law (fun n => (w n).oscillation H) (fun _ => 0)

def density (m : ℝ) (R₀ : ℝ → ℝ) (x) := m/(mean*R₀ x^2)

theorem balance (a : Axis c K ε m) (x) :
    (1/(mean*a.root x^2+ε^2))*(m-a.root x*a.oscillation Modes.first x)=a.g x := by
  have t := cycle.mean_pos
  have p := a.root_pos x
  have u : 0<mean*a.root x^2+ε^2 := by positivity
  have d : a.g x*(a.u x^2/2+ε^2)=m := a.density x
  rw [one_div,inv_mul_eq_div,div_eq_iff u.ne']
  simp only [Axis.oscillation,Axis.orbitValue,Modes.first]
  conv_lhs => lhs; rw [←d]
  field_simp
  ring

theorem Slices.density_law (v₁ : Slices w m R₀) :
    Law (fun n => (w n).g) (density m R₀) := by
  have b := cycle.mean_pos
  have x := (fixed (continuous_const (y:=mean))).mul (v₁.root.pow 2)
  have y := x.add ((number v₁.high).pow 2)
  have d := (fixed (continuous_const (y:=(1:ℝ)))).div y
    (fun n t => by
      have r := (w n).root_pos t
      exact (by positivity : 0<mean*(w n).root t^2+e₁ n^2).ne')
    (fun t => by
      have r := v₁.positive t
      exact (by positivity : 0<mean*R₀ t^2+0^2).ne')
  have h := (number v₁.mass).law.sub ((v₁.zero axial).mul v₁.root)
  apply (h.mul d).congr
  · exact fun n t => balance (w n) t
  intro t
  unfold density
  ring
end Frenet
end Recovery

end

/-! ## The three normal moments -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frenet
variable {K : ℝ}

open Average Oscillation.Rotor Oscillation.Rotor.Modes
variable {e₁ m₁ : ℕ → ℝ} {W₁ W₂ : ℝ → ℝ} {w z₀ : ∀ n,Axis c K (e₁ n) (m₁ n)}

variable {R₀ : ℝ → ℝ}

def Axis.cosine (w : Axis c K ε m) (x) := (w.u x/w.root x)^2/2
def Axis.sine (w : Axis c K ε m) (x) := w.p x/w.root x^2

theorem Axis.unit (a : Axis c K ε m) (x) : a.cosine x^2+a.sine x^2=1 := by
  have p := a.root_pos x
  have t := a.arclengthState.fourth (prim a.g x)
  rw [a.root_eq] at t
  simp only [Axis.arclengthState,Function.comp_apply,a.arc_left] at t
  unfold Axis.cosine Axis.sine
  field_simp
  linear_combination -4*t

theorem Slices.centered (v₁ : Slices w m R₀) {H : ℝ → ℝ → ℝ} (a : Centered H) :
    Law (fun n x => (w n).g x*(w n).orbitValue H x) (fun _ => 0) := by
  have d := (fixed (continuous_const (y:=(1:ℝ)))).div v₁.root
    (fun n x => ((w n).root_pos x).ne') (fun x => (v₁.positive x).ne')
  apply ((v₁.zero a).mul d).congr
  · intro n x
    have p := (w n).root_pos x
    unfold Axis.oscillation
    field_simp
  intro x
  exact mul_zero _

theorem Slices.second (v₁ : Slices w m R₀) :
    Law (fun n x => (w n).g x*(w n).cosine x^2)
      (fun x => density m R₀ x/3) := by
  apply ((v₁.centered Modes.square).add (v₁.density_law.mul
    (fixed (continuous_const (y:=(1/3:ℝ)))))).congr
  · intro n x
    unfold Axis.cosine Axis.orbitValue Modes.even
    ring
  intro x
  ring

theorem Slices.cross (v₁ : Slices w m R₀) :
    Law (fun n x => (w n).g x*((w n).cosine x*(w n).sine x)) (fun _ => 0) :=
  v₁.centered Modes.cross

theorem Slices.other (v₁ : Slices w m R₀) :
    Law (fun n x => (w n).g x*(w n).sine x^2)
      (fun x => 2*density m R₀ x/3) := by
  apply (v₁.density_law.sub v₁.second).congr
  · intro n x
    linear_combination -(w n).g x*((w n).unit x)
  intro x
  ring
end Frenet
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.root_hi
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.mode_cap
#print axioms LengthGrowth.LongChords.Recovery.Frenet.mode_law
#print axioms LengthGrowth.LongChords.Recovery.Frenet.balance
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Slices.density_law
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.unit
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Slices.centered
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Slices.second
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Slices.cross
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Slices.other
