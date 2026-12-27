import LengthGrowth.LongChords.TangentEnergy

/-! # Uniform square control and pointwise limits of second differences -/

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

theorem box_square (p : 0<h) (i : LocInt f) (j : LocInt (fun x => f x^2)) (w) :
    (back h f w/h)^2≤back h (fun x => f x^2) w/h := by
  let k := back h f w/h
  have v := j (w-h) w
  have u := intervalIntegral.integral_mono_on (sub_le_self w p.le)
    ((i _ _).const_mul (2*k)) (v.add (intervalIntegrable_const (c:=k^2)))
    (fun x _ => by linarith only [sq_nonneg (f x-k)])
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add v intervalIntegrable_const,intervalIntegral.integral_const,
    smul_eq_mul,sub_sub_cancel] at u
  have e : k*h=back h f w := div_mul_cancel₀ _ p.ne'
  change 2*k*back h f w≤back h (fun x => f x^2) w+h*k^2 at u
  rw [←e] at u
  change k^2≤_
  rw [le_div_iff₀ p]
  linarith only [u]

theorem adj_sq_le (p : Periodic f) (c : Continuous f) (a : Phase.AC2 1 f) (r : 0<h) :
    total (fun x => adj h f x^2)≤total (fun x => deriv f x^2) := by
  have l := full_int (deriv_loop p) a.1.intervalIntegrable_deriv
  have g : Periodic (fun x => deriv f x^2) := fun x => by simp only [deriv_loop p x]
  have i := full_int g a.2
  have b (x) : adj h f x^2≤back h (fun x => deriv f x^2) x/h := by
    have z := box_square r l i x
    rw [back,periodic_ftc p a.1] at z
    rw [adj,←neg_sub,neg_div,neg_sq]
    exact z
  apply (total_mon (f:=fun x => adj h f x^2) (g:=fun x => back h (fun y => deriv f y^2) x/h)
    ((adj_cont c _).pow 2) ((back_ct i _).div_const _) b).trans_eq
  rw [total,intervalIntegral.integral_div]
  exact congrArg (·/h) (back_total i g h) |>.trans (mul_div_cancel_left₀ _ r.ne')

theorem secant_sq_le (p : Periodic f) (c : Continuous f) (a : Phase.AC2 1 f) (r : 0<h) :
    total (fun x => secant h f x^2)≤total (fun x => deriv f x^2) := by
  have e : Periodic (fun x => adj h f x^2) := fun x => by simp only [adj_loop p _ _]
  have l : (fun x => secant h f x^2)=(fun x => adj h f (x+h)^2) := by
    funext x
    rw [adj,secant,add_sub_cancel_right,←neg_sub (f x),neg_div,neg_sq]
  rw [l,total_shift e]
  exact adj_sq_le p c a r

theorem secant_deriv (i : ∀ x,DifferentiableAt ℝ X x) (h x) :
    HasDerivAt (secant h X) (secant h (deriv X) x) x := by
  have e := (i (x+h)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const h)
  rw [mul_one] at e
  exact (e.sub (i x).hasDerivAt).div_const _

theorem second_sq (i : ∀ x,DifferentiableAt ℝ X x) (p : Periodic X)
    (c : Continuous (deriv X)) (a : Phase.AC2 1 (deriv X)) (r : 0<h) :
    total (fun x => adj h (secant h X) x^2)≤total (fun x => deriv (deriv X) x^2) := by
  have v := secant_cont (show Differentiable ℝ X from i).continuous h
  have l : deriv (secant h X)=secant h (deriv X) :=
    funext fun x => (secant_deriv i _ _).deriv
  have d : ContDiff ℝ 1 (secant h X) := contDiff_one_iff_deriv.mpr
    ⟨fun x => (secant_deriv i _ x).differentiableAt,l.symm ▸ secant_cont c h⟩
  have b : Phase.AC2 1 (secant h X) := ⟨d.contDiffOn.absolutelyContinuousOnInterval,
    ((d.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _⟩
  apply (adj_sq_le (Testing.periodic_secant p _) v b r).trans
  rw [l]
  exact secant_sq_le (deriv_loop p) c a r

end Balance
end Material
end Recovery

end

/-! ## Pointwise identification of the symmetric second difference -/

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

theorem chord_across (c : Continuous f) (e : DifferentiableAt ℝ f x) :
    Tendsto (fun h => avg h (secant h f) (x-h)) (𝓝[>] 0) (𝓝 (deriv f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε z
  obtain ⟨δ,d,w⟩ := Metric.eventually_nhds_iff.mp (e.hasDerivAt.isLittleO.bound (half_pos z))
  filter_upwards [Ioo_mem_nhdsGT d] with h a
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ (half_lt_self z)
  apply avg_close a.1 (secant_cont c h)
  intro y i
  rw [sub_add_cancel] at i
  have b : |y-x|=x-y := by rw [abs_of_nonpos (sub_nonpos.mpr i.2),neg_sub]
  have q : |y+h-x|=y+h-x := abs_of_nonneg (by linarith only [i.1])
  have j := w (y:=y) (by rw [Real.dist_eq,b];linarith only [i.1,a.2])
  have k := w (y:=y+h) (by rw [Real.dist_eq,q];linarith only [i.2,a.2])
  simp only [Real.norm_eq_abs,smul_eq_mul,b,q] at j k
  let r := fun t => f t-f x-(t-x)*deriv f x
  have l : secant h f y-deriv f x=(r (y+h)-r y)/h := by
    unfold r secant
    have := a.1
    field_simp
    ring
  rw [l,abs_div,abs_of_pos a.1,div_le_iff₀ a.1]
  exact (abs_sub _ _).trans ((add_le_add k j).trans_eq (by ring))

theorem adj_limit (e : DifferentiableAt ℝ f x) :
    Tendsto (fun h => adj h f x) (𝓝[>] 0) (𝓝 (-deriv f x)) := by
  apply (back_secant e).neg.congr'
  exact Eventually.of_forall fun h => by simp only [adj,secant,←sub_eq_add_neg,div_neg,neg_neg]

theorem second_limit (a : ∀ x,DifferentiableAt ℝ X x) (c : Continuous (deriv X))
    (e : DifferentiableAt ℝ (deriv X) x) :
    Tendsto (fun h => adj h (secant h X) x) (𝓝[>] 0) (𝓝 (-deriv (deriv X) x)) := by
  apply (chord_across c e).neg.congr'
  apply Eventually.of_forall
  intro h
  have v := secant_avg (secant_cont c h) (secant_deriv a h) h
  simp only [←v,secant,adj,sub_add_cancel,←neg_div,neg_sub]

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.box_square
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.adj_sq_le
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.secant_sq_le
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.secant_deriv
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.second_sq
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.chord_across
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.adj_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.second_limit
