import LengthGrowth.LongChords.SpatialChordRule

/-! # Localized transport identity for arbitrary positive loss -/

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

theorem LocInt.backshift (e : LocInt f) (h : ℝ) : LocInt (fun x => f (x-h)) := by
  simpa only [sub_eq_add_neg] using e.change (-h)

theorem primitive_balance (i : LocInt f) (j : LocAC g) (k : Continuous l)
    (e : ∀ᵐ x,q x=(f (x-h)-f x)+deriv g x-l x) (x) :
    prim q x=back h f 0-back h f x+(g x-g 0)-prim l x := by
  let e₁ := i.backshift h 0 x
  let e₂ := i 0 x
  let e₃ := j.slope 0 x
  have z : prim q x=(∫ t in (0:ℝ)..x,(f (t-h)-f t)+deriv g t-l t) :=
    intervalIntegral.integral_congr_ae (e.mono fun _ r _ => r)
  rw [z,intervalIntegral.integral_sub ((e₁.sub e₂).add e₃) (k.intervalIntegrable _ _),
    intervalIntegral.integral_add (e₁.sub e₂) e₃,intervalIntegral.integral_sub e₁ e₂,
    (j 0 x).integral_deriv_eq_sub,←back_increment i]
  rfl

theorem flux_balance (p : Positive B L₁)
    (i : LocInt f) (a : Periodic f) (j : LocAC g) (b : Periodic g) (c : Continuous g)
    (k : Continuous l) (e : ∀ᵐ x,q x=(f (x-h)-f x)+deriv g x-l x) :
    flux L₁ q=charge L₁ (fun x => back h f x-g x)-flux L₁ l := by
  let r := fun x => back h f x-g x
  have d : Continuous r := (back_ct i h).sub c
  have y : total q= -total l := by
    have z := primitive_balance i j k e 1
    rw [bdry (back_loop a h),bdry b,sub_self,sub_self,add_zero,zero_sub] at z
    exact z
  have u : potentialOf q=fun x => (r x-r 0)-potentialOf l x := by
    funext x
    rw [potentialOf,y,primitive_balance i j k e,potentialOf]
    unfold r
    ring
  have n : Continuous (fun x => r x-r 0) := d.sub continuous_const
  rw [flux,u,charge_sub p n.continuousOn (pot_ct (k.intervalIntegrable _ _)),
    charge_sub p d.continuousOn continuousOn_const,charge_const p,sub_zero]
  rfl

theorem flux_sum (p : Positive B L₁) (a : IntervalIntegrable f volume 0 1)
    (b : IntervalIntegrable g volume 0 1) :
    flux L₁ (fun x => f x+g x)=flux L₁ f+flux L₁ g := by
  have r := flux_sub p (a.add b) b
  simp only [add_sub_cancel_right] at r
  exact (eq_sub_iff_add_eq.mp r).symm

end Balance
end Material
end Recovery

end

/-! ## A localized identity including the cost of mass loss -/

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

def packet (κ h : ℝ) (χ X V : ℝ → ℝ) := back h (sample κ h χ X V)
def excess (κ h : ℝ) (χ X V : ℝ → ℝ) (x) := packet κ h χ X V x-edge κ h χ X V x
def defectMean (κ h : ℝ) (χ X V : ℝ → ℝ) :=
  total (edge κ h χ X V)/2-total (packet κ h χ X V)
def exertion (κ h : ℝ) (χ X V R Z : ℝ → ℝ) :=
  pair (adj h (momentum κ h χ X V)) R+pair (adj h (momentum κ h χ V X)) Z

theorem packet_ct (k : 0<κ) (i : Continuous χ)
    (u : LipschitzWith C.toNNReal X) (v : LipschitzWith C.toNNReal V) (h) :
    Continuous (packet κ h χ X V) := back_ct (sample_int k i u v h) h

theorem transport (p : Positive B L₁) (k : 0<κ) (i : ContDiff ℝ 1 χ) (l : Periodic χ)
    (u : LipschitzWith C.toNNReal X) (v : LipschitzWith C.toNNReal V)
    (a : Periodic X) (b : Periodic V) (h) :
    flux L₁ (work κ h χ X V)=charge L₁ (excess κ h χ X V)-flux L₁ (edge κ h (deriv χ) X V) :=
  flux_balance p (sample_int k i.continuous u v h) (sample_loop l a b κ h)
    (edge_ac k u v i h) (edge_loop l a b κ h) (edge_ct i.continuous u.continuous v.continuous κ h)
    (edge_ct (i.continuous_deriv le_rfl) u.continuous v.continuous κ h) (work_split k i u v h)

theorem split_rate (p : Positive B L₁) (k : 0<κ) (i : ContDiff ℝ 1 χ) (l : Periodic χ)
    (u : LipschitzWith C.toNNReal X) (v : LipschitzWith C.toNNReal V)
    (a : Periodic X) (b : Periodic V) (d : 0<m) (R Z : ℝ → ℝ) (h) :
    √m*chordRate κ h χ m L₁ X V R Z=
      L₁ (field (excess κ h χ X V))+L₁ 1*defectMean κ h χ X V-
        flux L₁ (edge κ h (deriv χ) X V)+m*exertion κ h χ X V R Z := by
  have e := product_slope u (adj_cont (momentum_ct k i.continuous u.continuous v.continuous h) h)
  have g := product_slope v (adj_cont (momentum_ct k i.continuous v.continuous u.continuous h) h)
  have z := transport p k i l u v a b h
  have w : total (excess κ h χ X V)=total (packet κ h χ X V)-total (edge κ h χ X V) :=
    intervalIntegral.integral_sub ((packet_ct k i.continuous u v h).intervalIntegrable _ _)
      ((edge_ct i.continuous u.continuous v.continuous κ h).intervalIntegrable _ _)
  unfold work at z
  rw [flux_sum p e g,charge,w] at z
  rw [chordRate,mul_add,←mul_assoc,←mul_assoc (√m) (√m),←pow_two,Real.sq_sqrt d.le,
    show √m*(-L₁ 1/(2*√m))= -L₁ 1/2 by have := Real.sqrt_pos.mpr d;field_simp]
  unfold action exertion defectMean
  rw [show ∀ x y f g : ℝ,m*(x/m+f+(y/m+g))=x+y+m*(f+g) by
    intro x y f g
    field_simp
    ring,z]
  ring

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LocInt.backshift
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.primitive_balance
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.flux_balance
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.flux_sum
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.packet_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.transport
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.split_rate
