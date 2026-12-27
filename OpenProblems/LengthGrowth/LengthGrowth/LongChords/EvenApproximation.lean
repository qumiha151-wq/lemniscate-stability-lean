import LengthGrowth.LongChords.RotorMoments

/-! # Uniform approximation of the translation modes by angular tests -/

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

namespace Moments
variable {n : ℕ} {f g W : ℝ → ℝ} {i j : ℝ}

/-- Linear combinations of the angular monomial tests after removing
their common, nonzero scalar factors. -/
inductive Tests (i j : ℝ) : (ℝ → ℝ) → Prop
  | zero : Tests i j (fun _ => 0)
  | basis (n : ℕ) : Tests i j (fun x => (2*n+j)*x^(n+2)-(2*n+i)*x^n)
  | add {f g : ℝ → ℝ} : Tests i j f → Tests i j g → Tests i j (fun x => f x+g x)
  | mul (a : ℝ) {f : ℝ → ℝ} : Tests i j f → Tests i j (fun x => a*f x)

inductive EvenPoly : (ℝ → ℝ) → Prop
  | zero : EvenPoly (fun _ => 0)
  | basis (n : ℕ) : EvenPoly (fun x => x^(2*n))
  | add {f g : ℝ → ℝ} : EvenPoly f → EvenPoly g → EvenPoly (fun x => f x+g x)
  | mul (a : ℝ) {f : ℝ → ℝ} : EvenPoly f → EvenPoly (fun x => a*f x)

theorem EvenPoly.ct (h : EvenPoly f) : Continuous f := by
  induction h with
  | zero => exact continuous_const
  | basis n => exact continuous_id'.pow _
  | add _ _ a b => exact a.add b
  | mul _ _ a => exact continuous_const.mul a

theorem EvenPoly.shift (h : EvenPoly f) (n : ℕ) :
    EvenPoly (fun x => x^(2*n)*f x) := by
  induction h with
  | zero => simpa only [mul_zero] using EvenPoly.zero
  | basis k => simpa only [mul_add,pow_add] using EvenPoly.basis (n+k)
  | add _ _ a b => simpa only [mul_add] using a.add b
  | mul r _ a => simpa only [mul_left_comm r] using a.mul r

theorem EvenPoly.prod (h : EvenPoly f) (r : EvenPoly g) : EvenPoly (fun x => f x*g x) := by
  induction h with
  | zero => simp only [zero_mul];exact EvenPoly.zero
  | basis n => exact r.shift n
  | add _ _ a b => simpa only [add_mul] using a.add b
  | mul s _ a => simpa only [mul_assoc] using a.mul s

end Moments
end Rotor
end Oscillation
end Recovery

end

/-! ## A uniform even approximation of the positive coordinate -/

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

namespace Moments
variable {n : ℕ} {f g W : ℝ → ℝ} {i j : ℝ}

def approx : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => fun x => approx n x+(x^2-(approx n x)^2)/2

theorem even (n) : EvenPoly (approx n) := by
  induction n with
  | zero => exact EvenPoly.zero
  | succ n v =>
    convert! v.add (((EvenPoly.basis 1).add ((v.prod v).mul (-1))).mul (1/2)) using 1
    funext x
    rw [approx]
    ring

theorem close (n : ℕ) (h : x∈Icc (0:ℝ) 1) :
    0≤approx n x ∧ approx n x≤x ∧ x-approx n x≤2/(n+2) := by
  obtain ⟨l,r⟩ := h
  induction n with
  | zero => norm_num [approx,l,r]
  | succ n v =>
    obtain ⟨a,b,d⟩ := v
    rw [approx,Nat.cast_succ]
    have p : 0≤x-approx n x := sub_nonneg.mpr b
    have q : x-approx n x≤1 := by linarith
    have u : 2/(n+2:ℝ)≤1 := by rw [div_le_iff₀ (by positivity)];linarith [Nat.cast_nonneg (α:=ℝ) n]
    refine ⟨by nlinarith,by nlinarith [mul_nonneg p (show 0≤2-(x+approx n x) by linarith)],?_⟩
    let z : ℝ := 2/(n+2:ℝ)
    calc
      _ ≤ (x-approx n x)-(x-approx n x)^2/2 := by nlinarith [mul_nonneg a p]
      _ ≤ z-z^2/2 := by
        have e : 0≤2-z-(x-approx n x) := by unfold z;linarith only [q,u]
        nlinarith only [mul_nonneg (show 0≤z-(x-approx n x) from sub_nonneg.mpr d) e]
      _ ≤ _ := by
        unfold z
        field_simp
        nlinarith

end Moments
end Rotor
end Oscillation
end Recovery

end

/-! ## Reduction of angular polynomial tests to one moment -/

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

namespace Moments
variable {n : ℕ} {f g W : ℝ → ℝ} {i j : ℝ}

def average (W f : ℝ → ℝ) := ∫ t in 0..period,W t*f (abscissa t)

structure Law (W : ℝ → ℝ) (i j : ℝ) : Prop where
  joint : Continuous W
  positive : ∀ t,0≤W t
  high : 0<j
  step : ∀ n : ℕ,(2*n+i)*average W (fun x => x^n)=
    (2*n+j)*average W (fun x => x^(n+2))

variable (law : Law W i j)
include law

theorem Law.basis (n : ℕ) :
    Tests i j (fun x => average W (fun _ => 1)*x^(2*n)-average W (fun y => y^(2*n))) := by
  induction n with
  | zero => simp only [mul_zero,pow_zero,mul_one,sub_self];exact Tests.zero
  | succ n h =>
    let b := 2*↑(2*n : ℕ)+j
    let a := 2*↑(2*n : ℕ)+i
    let m := average W (fun _ => 1)
    have v : 0<b := by unfold b;have := law.high;positivity
    have q := (Tests.basis (i:=i) (j:=j) (2*n)).mul (m/b)
    convert! q.add (h.mul (a/b)) using 1
    funext x
    rw [Nat.mul_succ]
    have z := law.step (2*n)
    unfold a b m
    unfold b at v
    field_simp
    linarith only [z]

theorem Law.center (e : EvenPoly f) :
    Tests i j (fun x => average W (fun _ => 1)*f x-average W f) := by
  induction e with
  | zero => simp [average];exact Tests.zero
  | basis n => exact law.basis n
  | @add f g a b u v =>
    convert! u.add v using 1
    funext x
    unfold average
    simp only [mul_add]
    rw [intervalIntegral.integral_add
      (f:=fun t => W t*f (abscissa t)) (g:=fun t => W t*g (abscissa t))
      ((law.joint.mul (a.ct.comp cx)).intervalIntegrable _ _)
      ((law.joint.mul (b.ct.comp cx)).intervalIntegrable _ _)]
    ring
  | @mul r f a u =>
    convert! u.mul r using 1
    funext x
    unfold average
    simp only [mul_left_comm _ r]
    rw [intervalIntegral.integral_const_mul]
    ring

end Moments
end Rotor
end Oscillation
end Recovery

end

/-! ## Uniform closure for the two angular components -/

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

namespace Moments
variable {n : ℕ} {f g W : ℝ → ℝ} {i j : ℝ}

def Reach (i j : ℝ) (f : ℝ → ℝ) := ∀ e : ℝ,0<e →
  ∃ g, Tests i j g ∧ ∀ x∈Icc (0:ℝ) 1, |f x-g x|≤e

theorem Reach.add (u : Reach i j f) (h : Tests i j g) :
    Reach i j (fun x => f x+g x) := by
  intro e v
  obtain ⟨p,t,w⟩ := u e v
  refine ⟨_,t.add h,fun x b => ?_⟩
  simpa only [add_sub_add_right_eq_sub] using w x b

theorem Reach.mul (u : Reach i j f) (a : ℝ) : Reach i j (fun x => a*f x) := by
  intro e v
  have r : 0 < |a|+1 := by positivity
  obtain ⟨p,t,w⟩ := u (e/(|a|+1)) (by positivity)
  refine ⟨_,t.mul a,fun x b => ?_⟩
  rw [←mul_sub,abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (w x b) (abs_nonneg _))
  rw [←mul_div_assoc,div_le_iff₀ r]
  nlinarith

theorem Law.reach (law : Law W i j) :
    Reach i j (fun x => average W (fun _ => 1)*x-average W id) := by
  intro e a
  let m := average W (fun _ => 1)
  have mp : 0≤m := intervalIntegral.integral_nonneg length.le (fun t _ =>
    mul_nonneg (law.positive t) zero_le_one)
  obtain ⟨n,r⟩ := exists_nat_gt (2*m/e)
  let q : ℝ := 2/(n+2)
  have k : m*q≤e := by
    rw [div_lt_iff₀ a] at r
    unfold q
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  refine ⟨_,law.center (even n),fun x h => ?_⟩
  let F := fun t => W t*abscissa t
  let G := fun t => W t*approx n (abscissa t)
  have u : Continuous F := law.joint.mul cx
  have v : Continuous G := law.joint.mul ((even n).ct.comp cx)
  have b : average W id-average W (approx n) ∈ Icc 0 (m*q) := by
    change (∫ t in 0..period,F t)-(∫ t in 0..period,G t) ∈ _
    rw [←intervalIntegral.integral_sub (u.intervalIntegrable _ _) (v.intervalIntegrable _ _)]
    constructor
    · apply intervalIntegral.integral_nonneg length.le
      intro t _
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (close n (within t)).2.1 (law.positive _))
    · have m₁ : m=(∫ t in 0..period,W t) := by simp [m,average]
      rw [m₁,←intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_mono_on length.le
        ((u.sub v).intervalIntegrable _ _) ((law.joint.mul continuous_const).intervalIntegrable _ _)
      intro t _
      simp only [F,G,Pi.sub_apply,Pi.mul_apply]
      rw [←mul_sub]
      exact mul_le_mul_of_nonneg_left (close n (within t)).2.2 (law.positive _)
  have z := close n h
  have j : 0≤m*(x-approx n x) := mul_nonneg mp (sub_nonneg.mpr z.2.1)
  have y := mul_le_mul_of_nonneg_left z.2.2 mp
  change |m*x-average W id-(m*approx n x-average W (approx n))|≤e
  change m*(x-approx n x)≤m*q at y
  rw [abs_le]
  constructor <;> linarith only [j,y,b.1,b.2,k]

end Moments
end Rotor
end Oscillation
end Recovery

end

/-! ## The angular projection for both components -/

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

namespace Moments
variable {n : ℕ} {f g W : ℝ → ℝ} {i j : ℝ}

theorem left_weight (n : ℕ) :
    average abscissa (fun x => x^n)=moment (n+1) := by
  simp only [average,moment,power,pow_succ']

def complement (t) := 1-abscissa t^2

theorem right_weight (n : ℕ) :
    average complement (fun x => x^n)=tail n := by
  unfold average tail moment
  rw [←intervalIntegral.integral_sub ((cpow _).intervalIntegrable _ _)
    ((cpow _).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [complement,power,pow_add]
  ring

theorem left_law : Law abscissa 3 5 where
  joint := cx
  positive := nonneg
  high := by norm_num
  step n := by rw [left_weight,left_weight];exact odd_step n

theorem right_law : Law complement 1 7 where
  joint := continuous_const.sub (cx.pow _)
  positive := fun t => sub_nonneg.mpr (pow_le_one₀ (nonneg t) (within t).2)
  high := by norm_num
  step n := by rw [right_weight,right_weight];exact tail_step n

theorem projection_even : Reach 3 5 (fun x => 5*x^2-2-3*mean*x) := by
  have a : average abscissa (fun _ => 1)=period*mean := by
    simpa using (left_weight 0).trans start.2.1
  have b : average abscissa id=period/3 := by
    change average abscissa (fun x => x)=_
    simpa using (left_weight 1).trans start.2.2.1
  have l := (left_law.reach.mul (-3/period)).add (Tests.basis 0)
  convert! l using 1
  funext x
  rw [a,b]
  have p := length
  norm_num
  field_simp
  ring

theorem projection_odd : Reach 1 7 (fun x => 5*x-3*mean) := by
  have a : average complement (fun _ => 1)=2*period/3 := by
    have r := right_weight 0
    norm_num [tail,start.1,start.2.2.1] at r
    linarith only [r]
  have b : average complement id=2*period*mean/5 := by
    have r := right_weight 1
    norm_num [tail,start.2.1,start.2.2.2] at r
    change average complement (fun x => x)=_
    linarith only [r]
  convert! right_law.reach.mul (15/(2*period)) using 1
  funext x
  rw [a,b]
  have p := length
  field_simp
  ring

end Moments
end Rotor
end Oscillation
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Moments.EvenPoly.prod
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Moments.even
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Moments.close
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Moments.Law.basis
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Moments.Law.center
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Moments.Law.reach
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Moments.projection_even
#print axioms LengthGrowth.LongChords.Recovery.Oscillation.Rotor.Moments.projection_odd
