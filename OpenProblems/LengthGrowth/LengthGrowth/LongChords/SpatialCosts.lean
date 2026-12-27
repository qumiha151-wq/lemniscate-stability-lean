import LengthGrowth.LongChords.RegularSubstitution

/-! # Clock weighted estimates for the phase evolution -/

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
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

variable {d₃ : ℝ} {W₀ : ℝ → (ℝ → ℝ) → ℝ}

variable {R₃ Z₃ A₅ : ℝ → ℝ}

variable {H₁ H₂ : ℝ}

structure Rated (P α B : ℝ) (f : ℝ → ℝ) : Prop where
  per : 0<P
  speed : 0<α
  ac : Phase.AC2 P f
  bound : ∀ x,|f x|≤B
  cost : α*Phase.normSq P (deriv f)≤B

theorem Rated.pos (i : Rated P α B f) : 0≤B := (abs_nonneg _).trans (i.bound 0)

theorem ac_diff (_p : 0<P) (a : AbsolutelyContinuousOnInterval f 0 P) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 P),DifferentiableAt ℝ f x := by
  filter_upwards [ae_restrict_of_ae a.ae_differentiableAt,ae_restrict_mem measurableSet_Ioc] with x h k
  exact h (Icc_subset_uIcc (Ioc_subset_Icc_self k))

theorem Rated.constant (p : 0<P) (a : 0<α) (x : ℝ) : Rated P α |x| (fun _ => x) := by
  refine ⟨p,a,⟨(LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval,?_⟩,
    fun _ => le_rfl,?_⟩
  · simp
  simp [Phase.normSq]

theorem Rated.binary (i : Rated P α B f) (j : Rated P α D g)
    (k : AbsolutelyContinuousOnInterval q 0 P)
    (b : ∀ x,|q x|≤A)
    (e : ∀ x,DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      |deriv q x|≤H₁*|deriv f x|+H₂*|deriv g x|) :
    Rated P α (A+2*(H₁^2*B+H₂^2*D)) q := by
  have z : 0≤A := (abs_nonneg _).trans (b 0)
  have v := i.pos
  have w := j.pos
  have h : IntervalIntegrable (fun x => 2*(H₁^2*deriv f x^2+H₂^2*deriv g x^2)) volume 0 P :=
    ((i.ac.2.const_mul _).add (j.ac.2.const_mul _)).const_mul _
  have a : ∀ᵐ x ∂volume.restrict (Ioc 0 P),
      |deriv q x^2|≤2*(H₁^2*deriv f x^2+H₂^2*deriv g x^2) := by
    filter_upwards [ac_diff i.per i.ac.1,ac_diff j.per j.ac.1] with x r t
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs (deriv q _)]
    apply (pow_le_pow_left₀ (abs_nonneg _) (e _ r t) 2).trans
    have y := sq_nonneg (H₁*|deriv f x|-H₂*|deriv g x|)
    rw [add_sq,mul_pow,mul_pow,sq_abs,sq_abs]
    rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs] at y
    linarith only [y]
  obtain ⟨l,m⟩ := capped_square i.per h ((measurable_deriv _).pow_const 2).aestronglyMeasurable a
  refine ⟨i.per,i.speed,⟨k,l⟩,fun x => (b x).trans (le_add_of_nonneg_right (by positivity)),?_⟩
  apply (mul_le_mul_of_nonneg_left m i.speed.le).trans
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (i.ac.2.const_mul _)
    (j.ac.2.const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  apply le_trans _ (le_add_of_nonneg_left z)
  rw [mul_left_comm,mul_add α,mul_left_comm α,mul_left_comm α]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left i.cost (sq_nonneg H₁))
    (mul_le_mul_of_nonneg_left j.cost (sq_nonneg H₂))) zero_le_two

end Balance
end Material
end Recovery

end

/-! ## Products and positive roots at the same clock speed -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

variable {d₃ : ℝ} {W₀ : ℝ → (ℝ → ℝ) → ℝ}

variable {R₃ Z₃ A₅ : ℝ → ℝ}

variable {H₁ H₂ : ℝ}

def sumCap (B D : ℝ) := B+D+2*((1:ℝ)^2*B+1^2*D)
def prodCap (B D : ℝ) := B*D+2*(D^2*B+B^2*D)
def rootCap (B δ : ℝ) := √B+2*((2*δ)⁻¹^2*B+0^2*B)
def invCap (B δ : ℝ) := δ⁻¹+2*((δ^2)⁻¹^2*B+0^2*B)

theorem Rated.add (i : Rated P α B f) (j : Rated P α D g) :
    Rated P α (sumCap B D) (fun x => f x+g x) := by
  apply i.binary j (i.ac.1.add j.ac.1) (fun x => (abs_add_le _ _).trans (add_le_add (i.bound x) (j.bound x)))
  intro x a b
  rw [(a.hasDerivAt.add b.hasDerivAt).deriv,one_mul,one_mul]
  exact abs_add_le _ _

theorem Rated.sub (i : Rated P α B f) (j : Rated P α D g) :
    Rated P α (sumCap B D) (fun x => f x-g x) := by
  apply i.binary j (i.ac.1.sub j.ac.1) (fun x => (abs_sub _ _).trans (add_le_add (i.bound x) (j.bound x)))
  intro x a b
  rw [(a.hasDerivAt.sub b.hasDerivAt).deriv,one_mul,one_mul]
  exact abs_sub _ _

theorem Rated.mul (i : Rated P α B f) (j : Rated P α D g) :
    Rated P α (prodCap B D) (fun x => f x*g x) := by
  apply i.binary j (i.ac.1.mul j.ac.1)
  · intro x
    rw [Pi.mul_apply,abs_mul]
    exact mul_le_mul (i.bound x) (j.bound x) (abs_nonneg _) i.pos
  intro x a b
  rw [(a.hasDerivAt.mul b.hasDerivAt).deriv]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,mul_comm |deriv f x|]
  exact add_le_add (mul_le_mul_of_nonneg_right (j.bound _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (i.bound _) (abs_nonneg _))

theorem Rated.recip (i : Rated P α B f) (h : 0<δ) (e : ∀ x,δ≤f x) :
    Rated P α (invCap B δ) (fun x => (f x)⁻¹) := by
  have p (x) := h.trans_le (e x)
  apply i.binary i (Phase.Time.inverse_ac i.ac.1 h (fun x _ => e x))
  · intro x
    rw [abs_of_pos (inv_pos.mpr (p x))]
    exact (inv_anti₀ h (e x))
  intro x a _
  have k : HasDerivAt (fun y => (f y)⁻¹) (-(deriv f x)/f x^2) x := a.hasDerivAt.inv (p x).ne'
  rw [k.deriv,abs_div,abs_neg,abs_of_nonneg (sq_nonneg (f x)),zero_mul,add_zero,inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (pow_le_pow_left₀ h.le (e x) 2)

theorem Rated.rad (i : Rated P α B (fun x => f x^2)) (h : 0<δ) (e : ∀ x,δ≤f x) :
    Rated P α (rootCap B δ) f := by
  have p (x) := h.trans_le (e x)
  have k : AbsolutelyContinuousOnInterval f 0 P := by
    apply Phase.Time.ac_of_control (i.ac.1.const_mul δ⁻¹)
    intro x y
    rw [Real.dist_eq,Real.dist_eq,←mul_sub,sq_sub_sq,abs_mul,abs_mul,
      abs_of_pos (inv_pos.mpr h),abs_of_pos (add_pos (p x) (p y)),←mul_assoc,←mul_assoc]
    apply le_mul_of_one_le_left (abs_nonneg _)
    rw [mul_assoc,inv_mul_eq_div]
    have t : 1≤(f x+f y)/δ := by
      rw [le_div_iff₀ h,one_mul]
      exact (e x).trans (le_add_of_nonneg_right (p y).le)
    linarith
  apply i.binary i k
  · intro x
    rw [abs_of_pos (p x)]
    exact Real.le_sqrt_of_sq_le ((le_abs_self _).trans (i.bound _))
  intro x a _
  have z := a.hasDerivAt.sqrt (sq_pos_of_pos (p x)).ne'
  have g (x) := Real.sqrt_sq (p x).le
  simp only [g] at z
  rw [z.deriv,abs_div,abs_of_pos (mul_pos two_pos (p x)),zero_mul,add_zero,inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by gcongr;exact e _)

end Balance
end Material
end Recovery

end

/-! ## The three gradient tests and the physical velocity -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

variable {d₃ : ℝ} {W₀ : ℝ → (ℝ → ℝ) → ℝ}

variable {R₃ Z₃ A₅ : ℝ → ℝ}

variable {H₁ H₂ : ℝ}

variable {z₀ : Phase.Slice P}

def sqCap (B : ℝ) := prodCap B B
def gradCap (B D a b : ℝ) := prodCap (sumCap (prodCap |a| (sqCap (sqCap B))) |b|) D
def tangentCap (B D δ : ℝ) := prodCap |-2| (prodCap D (invCap (sqCap B) δ))
def speedCap (B D : ℝ) := (3*mean*B^4)^2*prodCap (sqCap B) D

theorem Rated.square (i : Rated P α B f) :
    Rated P α (sqCap B) (fun x => f x^2) := by
  simpa only [pow_two,sqCap] using i.mul i

theorem Rated.test (i : Rated P α B f) (h : B≤α*d) : Phase.Time.Tested P d f :=
  ⟨i.ac.sq,le_of_mul_le_mul_left (i.cost.trans h) i.speed⟩

theorem Rated.grad (i : Rated P α B z₀.u) (j : Rated P α D f) (a b : ℝ) :
    Rated P α (gradCap B D a b) (z₀.grad a b f) := by
  have r := Rated.constant i.per i.speed
  have k : Rated P α (sqCap (sqCap B)) (fun x => z₀.u x^4) := by
    simpa only [←pow_mul,show 2*2=4 by decide] using i.square.square
  exact (((r a).mul k).sub (r b)).mul j

theorem Rated.tangent (i : Rated P α B z₀.u) (j : Rated P α D f)
    (p : 0<δ) (h : ∀ x,δ≤z₀.u x^2) :
    Rated P α (tangentCap B D δ) (fun x => -2*z₀.tangent f x) := by
  simp only [Phase.Slice.tangent,div_eq_mul_inv]
  exact (Rated.constant i.per i.speed (-2)).mul (j.mul (i.square.recip p h))

theorem square_to_sq (_p : 0<P) (a : Measurable f)
    (h : IntervalIntegrable (fun x => f x^2) volume 0 P) : Phase.Sq P f := by
  refine ⟨?_,h⟩
  apply (h.add (intervalIntegrable_const (c:=(1:ℝ)))).mono_fun' a.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  simp only [Real.norm_eq_abs]
  nlinarith only [sq_nonneg (|f x|-1),sq_nonneg (f x),sq_abs (f x)]

theorem Rated.velocity (i : Rated P α B z₀.u) (j : Rated P α D f)
    (cu : Continuous z₀.u) (cf : Continuous f) :
    Phase.Sq P (z₀.velocity mean f) ∧ α*Phase.normSq P (z₀.velocity mean f)≤speedCap B D := by
  let g := fun x => z₀.u x^2*f x
  have k : Rated P α (prodCap (sqCap B) D) g := i.square.mul j
  have y : ∀ᵐ x ∂volume.restrict (Ioc 0 P),
      |z₀.velocity mean f x^2|≤(3*mean*B^4)^2*deriv g x^2 := by
    filter_upwards [ac_diff i.per j.ac.1,ac_diff i.per i.ac.1] with x a b
    rw [z₀.velo_formula a b,abs_of_nonneg (sq_nonneg _),mul_pow,←sq_abs (-3*mean*_)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos cycle.mean_pos,abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (i.bound x) 4)
      (mul_nonneg (by norm_num) cycle.mean_pos.le)
  have b : Measurable (z₀.velocity mean f) := by
    have u := cu.measurable
    have v := cf.measurable
    unfold Phase.Slice.velocity
    fun_prop
  obtain ⟨r,t⟩ := capped_square i.per (k.ac.2.const_mul ((3*mean*B^4)^2)) (b.pow_const 2).aestronglyMeasurable y
  refine ⟨square_to_sq i.per b r,?_⟩
  apply (mul_le_mul_of_nonneg_left t i.speed.le).trans
  rw [intervalIntegral.integral_const_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left k.cost (sq_nonneg _)

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Rated.constant
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Rated.binary
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Rated.add
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Rated.sub
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Rated.mul
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Rated.recip
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Rated.rad
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Rated.grad
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Rated.tangent
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Rated.velocity
