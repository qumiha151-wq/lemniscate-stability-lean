import LengthGrowth.LongChords.CrossingChords

/-! # Differentiation with respect to the chord length -/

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

theorem coord_delta {t r : ℝ} (i : |a|≤t^2) (j : |b|≤r^2) :
    a^2-b^2≤(t^2+r^2)*|a-b| := by
  rw [sq_sub_sq]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add i j)) (abs_nonneg _)

theorem last_shell (κ a b) : |κ|≤shell κ a b^2 := by
  rw [shell_sq,←Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))

theorem delta_norm (a b c x y z : ℝ) :
    shell c a b^2-shell z x y^2≤|a-x|+|b-y|+|c-z| := by
  have r := first_shell c a b
  have s := first_shell z x y
  have p := first_shell c b a
  have q := first_shell z y x
  rw [flip_shell c b a] at p
  rw [flip_shell z y x] at q
  have f := add_le_add (add_le_add (coord_delta r s) (coord_delta p q))
    (coord_delta (last_shell c a b) (last_shell z x y))
  have e : 0≤shell c a b^2+shell z x y^2 := by positivity
  rcases e.eq_or_lt with i|i
  · have h : shell c a b^2-shell z x y^2≤0 := by linarith only [i,sq_nonneg (shell z x y)]
    exact h.trans (by positivity)
  apply le_of_mul_le_mul_left _ i
  linear_combination f + shell_pow c a b - shell_pow z x y

theorem delta_shell (a b c x y z : ℝ) :
    |shell c a b-shell z x y| *shell z x y≤|a-x|+|b-y|+|c-z| := by
  apply (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (shell_nonneg c a b))
    (abs_nonneg (shell c a b-shell z x y))).trans
  rw [mul_comm,←abs_of_nonneg (add_nonneg (shell_nonneg c a b) (shell_nonneg z x y)),←abs_mul,
    ←sq_sub_sq]
  apply abs_le.mpr
  exact ⟨by rw [neg_le,neg_sub,abs_sub_comm a x,abs_sub_comm b y,abs_sub_comm c z]
            exact delta_norm x y z a b c,delta_norm _ _ _ _ _ _⟩

theorem bare_slope_cap (d : Slice C X V) (k : 0<κ) (p : 0<h) (t x) :
    |slope (fun r => bare κ X V r x) h t|≤(C+C+κ)/√(κ*h) := by
  have u {f} (e : LipschitzWith C.toNNReal f) :
      |(f (x+t)-f x)-(f (x+h)-f x)|≤C*|t-h| := by
    have i := e.dist_le_mul (x+t) (x+h)
    rw [dist_add_left,Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ d.cap] at i
    rwa [sub_sub_sub_cancel_right]
  rw [slope_def_field]
  by_cases m : t=h
  · have := d.cap
    simpa [m] using (show 0≤(C+C+κ)/√(κ*h) by positivity)
  rw [abs_div,div_le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr m)) (by positivity)]
  have e := floor_shell (κ*h) (X (x+h)-X x) (V (x+h)-V x)
  rw [abs_of_pos (mul_pos k p)] at e
  apply (mul_le_mul_of_nonneg_left e (abs_nonneg _)).trans
  apply (delta_shell _ _ _ _ _ _).trans
  rw [←mul_sub,abs_mul,abs_of_pos k,add_mul,add_mul]
  exact add_le_add (add_le_add (u d.one) (u d.two)) le_rfl

end Balance
end Material
end Recovery

end

/-! ## The derivative of a finite chord with respect to its scale -/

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

def speedBare (κ : ℝ) (X V : ℝ → ℝ) (h x) :=
  ((X (x+h)-X x)*deriv X (x+h)+(V (x+h)-V x)*deriv V (x+h)+κ*h*κ)/
    (2*bare κ X V h x^3)

theorem shell_three (i : HasDerivAt f a x) (j : HasDerivAt g b x) (l : HasDerivAt q c x)
    (p : 0<q x) :
    HasDerivAt (fun y => shell (q y) (f y) (g y))
      ((f x*a+g x*b+q x*c)/(2*shell (q x) (f x) (g x)^3)) x := by
  have r := ((i.pow 2).add (j.pow 2)).add (l.pow 2)
  simp only [Nat.cast_ofNat,show 2-1=1 by decide,pow_one] at r
  have u : 0<f x^2+g x^2+q x^2 := by positivity
  have t := (r.sqrt u.ne').sqrt (Real.sqrt_pos.mpr u).ne'
  have v := shell_pos p (f x) (g x)
  convert t using 1
  · rfl
  change _ = (2*f x*a+2*g x*b+2*q x*c)/(2*√(f x^2+g x^2+q x^2))/(2*shell (q x) (f x) (g x))
  rw [←shell_sq]
  field_simp

theorem bare_deriv (d : Slice C X V) (k : 0<κ) (p : 0<h) :
    ∀ᵐ x,HasDerivAt (fun t => bare κ X V t x) (speedBare κ X V h x) h := by
  have z := (measurePreserving_add_right volume h).quasiMeasurePreserving
  filter_upwards [z.ae (LocAC.lip d.one).ae,z.ae (LocAC.lip d.two).ae] with x i j
  have e {f : ℝ → ℝ} (u : DifferentiableAt ℝ f (x+h)) :
      HasDerivAt (fun t => f (x+t)-f x) (deriv f (x+h)) h := by
    have r := (u.hasDerivAt.comp h ((hasDerivAt_id' h).const_add x)).sub_const (f x)
    rw [mul_one] at r
    exact r
  have l : HasDerivAt (fun t => κ*t) κ h := by simpa using (hasDerivAt_id' h).const_mul κ
  exact shell_three (e i) (e j) l (mul_pos k p)

end Balance
end Material
end Recovery

end

/-! ## Comparison with the packet of transported phase -/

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

theorem bare_speed_int (d : Slice C X V) (k : 0<κ) (p : 0<h) :
    LocInt (speedBare κ X V h) := by
  have i : Continuous (fun x => X (x+h)-X x) :=
    (d.one.continuous.comp (continuous_id.add continuous_const)).sub d.one.continuous
  have j : Continuous (fun x => V (x+h)-V x) :=
    (d.two.continuous.comp (continuous_id.add continuous_const)).sub d.two.continuous
  have e : Continuous (fun x => (2*bare κ X V h x^3)⁻¹) :=
    (continuous_const.mul ((bare_fix d.one.continuous d.two.continuous κ h).pow 3)).inv₀ fun x =>
      ne_of_gt (mul_pos (by norm_num) (pow_pos (shell_pos (mul_pos k p) _ _) _))
  intro a b
  unfold speedBare
  simp only [div_eq_mul_inv]
  exact ((((LocAC.lip d.one).slope.change h a b).continuousOn_mul i.continuousOn).add
    (((LocAC.lip d.two).slope.change h a b).continuousOn_mul j.continuousOn)
    |>.add intervalIntegrable_const).mul_continuousOn e.continuousOn

theorem bare_speed_ge (k : 0<κ) (p : 0<h) (X V x) :
    √h*sample κ h (fun _ => 1) X V x≤speedBare κ X V h x := by
  let u := secant h X x
  let v := secant h V x
  let a := shell κ u v
  have e : 0<a := shell_pos k _ _
  have s := Real.sqrt_pos.mpr p
  rw [speedBare,bare_scale κ X V x p,
    show X (x+h)-X x=u*h from (div_mul_cancel₀ _ p.ne').symm,
    show V (x+h)-V x=v*h from (div_mul_cancel₀ _ p.ne').symm]
  simp only [sample,momentum,sensitivity,one_mul,flip_shell κ (secant h V x) (secant h X x)]
  change √h*((u/(2*a^3)*deriv X (x+h)+v/(2*a^3)*deriv V (x+h))/h)≤
    (u*h*deriv X (x+h)+v*h*deriv V (x+h)+κ*h*κ)/(2*(√h*a)^3)
  rw [mul_pow,show √h^3=h*√h by rw [pow_succ,Real.sq_sqrt p.le]]
  field_simp
  rw [Real.sq_sqrt p.le]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) p.le

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.coord_delta
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.last_shell
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.delta_norm
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.delta_shell
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.bare_slope_cap
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.shell_three
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.bare_deriv
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.bare_speed_int
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.bare_speed_ge
