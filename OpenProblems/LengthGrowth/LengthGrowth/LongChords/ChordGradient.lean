import LengthGrowth.LongChords.WeakPairing

/-! # An exact differential for the chord gradient -/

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

def factor (κ a b x y : ℝ) :=
  a*(shell κ x y^2+shell κ x y*shell κ a b+shell κ a b^2)/
    (2*shell κ x y^3*shell κ a b^3)
def col (κ a b x y : ℝ) :=
  1/(2*shell κ x y^3)-factor κ a b x y*coeff κ a b x y
def side (κ a b x y : ℝ) :=
  -(factor κ a b x y*coeff κ b a y x)

theorem sens_step (k : 0<κ) (a b x y) :
    sensitivity κ x y-sensitivity κ a b=
      col κ a b x y*(x-a)+side κ a b x y*(y-b) := by
  have g := shell_pos k a b
  have j := shell_pos k x y
  have e : sensitivity κ x y-sensitivity κ a b=
      1/(2*shell κ x y^3)*(x-a)-factor κ a b x y*(shell κ x y-shell κ a b) := by
    unfold sensitivity factor
    field_simp
    ring
  rw [e,shell_step k]
  unfold col side
  ring

theorem coeff_upper (i : 0<shell κ a b) (j : 0<shell κ x y) :
    |coeff κ a b x y|≤1/(shell κ x y+shell κ a b) := by
  rw [coeff,abs_div,abs_of_pos (by positivity :
    0<(shell κ x y+shell κ a b)*(shell κ x y^2+shell κ a b^2))]
  rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rw [mul_comm,one_mul]
  exact mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add (first_shell _ _ _) (first_shell _ _ _))) (by positivity)

theorem factor_product (p : 0<δ) (i : δ≤shell κ a b) (j : δ≤shell κ x y)
    (l : |z|≤1/(shell κ x y+shell κ a b)) :
    |factor κ a b x y*z|≤1/δ^3 := by
  let r := shell κ x y
  let s := shell κ a b
  have h : 0<r := p.trans_le j
  have k : 0<s := p.trans_le i
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left l (abs_nonneg _)).trans
  change |a*(r^2+r*s+s^2)/(2*r^3*s^3)| *(1/(r+s))≤_
  rw [abs_div,abs_mul,abs_of_pos (by positivity : 0<r^2+r*s+s^2),
    abs_of_pos (by positivity : 0<2*r^3*s^3)]
  have u : |a|≤s^2 := first_shell κ a b
  have v : r^2+r*s+s^2≤(r+s)^2 := by nlinarith only [mul_nonneg h.le k.le]
  apply (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul u v (by positivity) (by positivity)) (by positivity))
      (by positivity)).trans
  have c : (r+s)/(2*r^3*s)=1/2*(1/(r^2*s)+1/r^3) := by field_simp
  rw [show s^2*(r+s)^2/(2*r^3*s^3)*(1/(r+s))=(r+s)/(2*r^3*s) by field_simp,c]
  have f : δ^3≤r^2*s := by rw [pow_succ];gcongr
  have g : δ^3≤r^3 := pow_le_pow_left₀ p.le j 3
  linarith only [one_div_le_one_div_of_le (pow_pos p 3) f,one_div_le_one_div_of_le (pow_pos p 3) g]

theorem col_bound (p : 0<δ) (i : δ≤shell κ a b) (j : δ≤shell κ x y) :
    |col κ a b x y|≤2/δ^3 ∧ |side κ a b x y|≤2/δ^3 := by
  have h := p.trans_le i
  have k := p.trans_le j
  constructor
  · apply (abs_sub _ _).trans
    rw [abs_of_pos (by positivity : 0<1/(2*shell κ x y^3)),show (2:ℝ)/δ^3=1/δ^3+1/δ^3 by ring]
    apply add_le_add _ (factor_product p i j (coeff_upper h k))
    apply one_div_le_one_div_of_le (by positivity)
    exact (pow_le_pow_left₀ p.le j 3).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  rw [side,abs_neg]
  apply (factor_product p i j _).trans (div_le_div_of_nonneg_right one_le_two (by positivity))
  rw [flip_shell κ x y,flip_shell κ a b]
  apply coeff_upper
  · rwa [flip_shell]
  rwa [flip_shell]

end Balance
end Material
end Recovery

end

/-! ## Continuity of the two gradient coefficients -/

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

section
variable {ι : Type*} {l : Filter ι} {U J₁ J₂ A B : ι → ℝ}

theorem shell_lim (k : Tendsto U l (𝓝 κ)) (i : Tendsto J₁ l (𝓝 a))
    (j : Tendsto J₂ l (𝓝 b)) :
    Tendsto (fun t => shell (U t) (J₁ t) (J₂ t)) l (𝓝 (shell κ a b)) :=
  (((i.pow 2).add (j.pow 2)).add (k.pow 2)).sqrt.sqrt

theorem sens_lim (k : Tendsto U l (𝓝 κ)) (i : Tendsto J₁ l (𝓝 a)) (j : Tendsto J₂ l (𝓝 b))
    (r : 0<shell κ a b) :
    Tendsto (fun t => sensitivity (U t) (J₁ t) (J₂ t)) l (𝓝 (sensitivity κ a b)) :=
  i.div (((shell_lim k i j).pow 3).const_mul 2) (by positivity)

theorem coeff_lim (k : Tendsto U l (𝓝 κ)) (i : Tendsto J₁ l (𝓝 a)) (j : Tendsto J₂ l (𝓝 b))
    (u : Tendsto A l (𝓝 x)) (v : Tendsto B l (𝓝 y))
    (r : 0<shell κ a b) (s : 0<shell κ x y) :
    Tendsto (fun t => coeff (U t) (J₁ t) (J₂ t) (A t) (B t)) l (𝓝 (coeff κ a b x y)) := by
  have f := shell_lim k i j
  have g := shell_lim k u v
  exact (u.add i).div ((g.add f).mul ((g.pow 2).add (f.pow 2))) (by positivity)

theorem col_lim (k : Tendsto U l (𝓝 κ)) (i : Tendsto J₁ l (𝓝 a)) (j : Tendsto J₂ l (𝓝 b))
    (u : Tendsto A l (𝓝 x)) (v : Tendsto B l (𝓝 y))
    (r : 0<shell κ a b) (s : 0<shell κ x y) :
    Tendsto (fun t => col (U t) (J₁ t) (J₂ t) (A t) (B t)) l (𝓝 (col κ a b x y)) ∧
    Tendsto (fun t => side (U t) (J₁ t) (J₂ t) (A t) (B t)) l (𝓝 (side κ a b x y)) := by
  have f := shell_lim k i j
  have g := shell_lim k u v
  have e : Tendsto (fun t => factor (U t) (J₁ t) (J₂ t) (A t) (B t)) l (𝓝 (factor κ a b x y)) :=
    (i.mul (((g.pow 2).add (g.mul f)).add (f.pow 2))).div
      (((g.pow 3).const_mul 2).mul (f.pow 3)) (by positivity)
  exact ⟨(tendsto_const_nhds.div ((g.pow 3).const_mul 2) (by positivity)).sub
      (e.mul (coeff_lim k i j u v r s)),
    (e.mul (coeff_lim k j i v u (by rwa [flip_shell]) (by rwa [flip_shell]))).neg⟩
end

end Balance
end Material
end Recovery

end

/-! ## Pointwise variation of the weighted chord gradient -/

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

def variation (κ : ℝ) (χ F G : ℝ → ℝ) (x) :=
  deriv χ x*sensitivity κ (F x) (G x)+χ x*
    (col κ (F x) (G x) (F x) (G x)*deriv F x+
     side κ (F x) (G x) (F x) (G x)*deriv G x)

theorem adj_step (k : 0<κ) (h χ X V x) :
    adj h (momentum κ h χ X V) x=
      adj h χ x*sensitivity κ (secant h X x) (secant h V x)+χ (x-h)*
        (col κ (secant h X x) (secant h V x) (secant h X (x-h)) (secant h V (x-h))*
          adj h (secant h X) x+
         side κ (secant h X x) (secant h V x) (secant h X (x-h)) (secant h V (x-h))*
          adj h (secant h V) x) := by
  have e (a b c d u v : ℝ) : (u*sensitivity κ c d-v*sensitivity κ a b)/h=
      (u-v)/h*sensitivity κ a b+u*(col κ a b c d*((c-a)/h)+side κ a b c d*((d-b)/h)) := by
    have l := sens_step k a b c d
    linear_combination u/h*l
  exact e _ _ _ _ _ _

theorem adj_point (k : 0<κ) (i : ContDiff ℝ 1 χ)
    (p : ∀ x,DifferentiableAt ℝ X x) (q : ∀ x,DifferentiableAt ℝ V x)
    (a : Continuous (deriv X)) (b : Continuous (deriv V))
    (e : DifferentiableAt ℝ (deriv X) x) (f : DifferentiableAt ℝ (deriv V) x) :
    Tendsto (fun h => adj h (momentum κ h χ X V) x) (𝓝[>] 0)
      (𝓝 (-variation κ χ (deriv X) (deriv V) x)) := by
  have r {X : ℝ → ℝ} (v : DifferentiableAt ℝ X x) :
      Tendsto (fun h => secant h X (x-h)) (𝓝[>] 0) (𝓝 (deriv X x)) := by
    simp only [secant_flip]
    exact back_secant v
  have s := secant_limit (p x)
  have t := secant_limit (q x)
  have g := shell_pos k (deriv X x) (deriv V x)
  obtain ⟨u,v⟩ := col_lim tendsto_const_nhds s t (r (p x)) (r (q x)) g g
  have z : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have l : Tendsto (fun h => χ (x-h)) (𝓝[>] 0) (𝓝 (χ x)) := by
    simpa using! (i.continuous.tendsto (x-0)).comp (z.const_sub x)
  have y := ((adj_limit (i.differentiable (by decide) x)).mul (sensitivity_limit k s t)).add
    (l.mul ((u.mul (second_limit p a e)).add (v.mul (second_limit q b f))))
  simp only [adj_step k]
  simp only [variation,neg_mul,mul_neg,←neg_add] at *
  exact y

end Balance
end Material
end Recovery

end

/-! ## A common quadratic estimate for all chord variations -/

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

theorem sens_cap (p : 0<δ) (e : δ≤shell κ a b) :
    |sensitivity κ a b|≤1/(2*δ) := by
  have v := p.trans_le e
  rw [sensitivity,abs_div,abs_of_pos (by positivity : 0<2*shell κ a b^3)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul,show 2*shell κ a b^3=shell κ a b^2*(2*shell κ a b) by ring]
  exact mul_le_mul (first_shell _ _ _) (by gcongr) (by positivity) (by positivity)

def intercept (δ L : ℝ) := L*(1/(2*δ))
def multiplier (δ : ℝ) (χ : ℝ → ℝ) := ‖field χ‖*(2/δ^3)
def controlSq (δ L : ℝ) (χ : ℝ → ℝ) (u v : ℝ) :=
  3*intercept δ L^2+3*multiplier δ χ^2*(u^2+v^2)

theorem control_sq (p : 0<δ) (i : δ≤shell κ a b) (j : δ≤shell κ x y)
    {u v d w L : ℝ} (q : |d|≤L) (r : |w|≤‖field χ‖) :
    (d*sensitivity κ a b+w*(col κ a b x y*u+side κ a b x y*v))^2≤controlSq δ L χ u v := by
  obtain ⟨m,n⟩ := col_bound p i j
  have c : |d*sensitivity κ a b|≤ intercept δ L := by
    rw [abs_mul]
    exact mul_le_mul q (sens_cap p i) (abs_nonneg _) ((abs_nonneg _).trans q)
  have g : |w*col κ a b x y|≤multiplier δ χ := by
    rw [abs_mul]
    exact mul_le_mul r m (abs_nonneg _) (norm_nonneg _)
  have h : |w*side κ a b x y|≤multiplier δ χ := by
    rw [abs_mul]
    exact mul_le_mul r n (abs_nonneg _) (norm_nonneg _)
  have e {u v a b c : ℝ} (t : |a|≤ intercept δ L) (f : |b|≤multiplier δ χ)
      (l : |c|≤multiplier δ χ) : (a+(b*u+c*v))^2≤controlSq δ L χ u v := by
    have a₁ := pow_le_pow_left₀ (abs_nonneg _) t 2
    have b₁ := pow_le_pow_left₀ (abs_nonneg _) f 2
    have c₁ := pow_le_pow_left₀ (abs_nonneg _) l 2
    rw [sq_abs] at a₁ b₁ c₁
    unfold controlSq
    nlinarith only [a₁,mul_le_mul_of_nonneg_right b₁ (sq_nonneg u),
      mul_le_mul_of_nonneg_right c₁ (sq_nonneg v),sq_nonneg (a-b*u),sq_nonneg (a-c*v),
      sq_nonneg (b*u-c*v)]
  rw [mul_add,←mul_assoc w,←mul_assoc w]
  exact e c g h

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.sens_step
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.coeff_upper
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.factor_product
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.col_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.shell_lim
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.sens_lim
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.coeff_lim
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.col_lim
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.adj_step
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.adj_point
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.sens_cap
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.control_sq
