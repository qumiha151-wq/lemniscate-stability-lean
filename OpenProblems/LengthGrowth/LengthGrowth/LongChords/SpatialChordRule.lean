import LengthGrowth.LongChords.ChordChainRule

/-! # Spatial differentiation and periodic averaging of chord work -/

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

def LocAC (f : ℝ → ℝ) := ∀ a b,AbsolutelyContinuousOnInterval f a b
def LocInt (f : ℝ → ℝ) := ∀ a b,IntervalIntegrable f volume a b

theorem LocAC.ae (p : LocAC f) : ∀ᵐ x,DifferentiableAt ℝ f x := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ => (p (-n) n).ae_differentiableAt] with x hx
  obtain ⟨n,l⟩ := exists_nat_gt |x|
  exact hx n (Icc_subset_uIcc (abs_le.mp l.le))

theorem LocAC.slope (p : LocAC f) : LocInt (deriv f) :=
  fun a b => (p a b).intervalIntegrable_deriv

theorem LocAC.lip {D : NNReal} (p : LipschitzWith D f) : LocAC f :=
  fun _ _ => p.lipschitzOnWith.absolutelyContinuousOnInterval

theorem shift_lip {D : NNReal} (p : LipschitzWith D f) (h : ℝ) :
    LipschitzWith D (fun x => f (x+h)) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [dist_add_right] using p.dist_le_mul (x+h) (y+h)

theorem LocAC.root (p : LocAC f) (h : 0<ε) (l : ∀ x, ε≤f x) :
    LocAC (fun x => √(f x)) := by
  intro a b
  have r : 0<√ε := Real.sqrt_pos.mpr h
  apply Phase.Time.ac_of_control ((p a b).const_mul (√ε)⁻¹)
  intro s t
  rw [Real.dist_eq,Real.dist_eq,←mul_sub,abs_mul,abs_of_pos (inv_pos.mpr r)]
  apply le_trans _ (show (√ε)⁻¹*|f s-f t|≤9*((√ε)⁻¹*|f s-f t|) from
    le_mul_of_one_le_left (by positivity) (by norm_num))
  rw [←div_eq_inv_mul,le_div_iff₀ r]
  have v := le_add_of_le_of_nonneg (Real.sqrt_le_sqrt (l s)) (Real.sqrt_nonneg (f t))
  apply (mul_le_mul_of_nonneg_left v (abs_nonneg (√(f s)-√(f t)))).trans
  rw [←abs_of_nonneg (r.le.trans v),←abs_mul,mul_comm,←sq_sub_sq,Real.sq_sqrt (h.le.trans (l s)),
    Real.sq_sqrt (h.le.trans (l t))]

theorem LocInt.change (p : LocInt f) (h : ℝ) : LocInt (fun x => f (x+h)) := by
  intro a b
  simpa only [add_sub_cancel_right] using (p (a+h) (b+h)).comp_add_right h

end Balance
end Material
end Recovery

end

/-! ## Spatial chain rule on Lipschitz slices -/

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

theorem shell_deriv (k : 0<κ) (i : HasDerivAt f a x) (j : HasDerivAt g b x) :
    HasDerivAt (fun y => shell κ (f y) (g y))
      (sensitivity κ (f x) (g x)*a+sensitivity κ (g x) (f x)*b) x := by
  have r := (((i.pow 2).add (j.pow 2)).add_const (κ^2))
  simp only [Pi.pow_apply,Pi.add_apply,Nat.cast_ofNat,show 2-1=1 by decide,pow_one] at r
  have p : 0<f x^2+g x^2+κ^2 := by positivity
  have t := (r.sqrt p.ne').sqrt (Real.sqrt_pos.mpr p).ne'
  have v := shell_pos k (f x) (g x)
  unfold sensitivity
  rw [flip_shell κ (g x)]
  convert t using 1
  · rfl
  change _ = (2*f x*a+2*g x*b)/(2*√(f x^2+g x^2+κ^2))/(2*shell κ (f x) (g x))
  rw [←shell_sq]
  field_simp

theorem shell_ac (k : 0<κ) (u : LocAC f) (v : LocAC g) :
    LocAC (fun x => shell κ (f x) (g x)) := by
  have e : LocAC (fun x => f x^2+g x^2+κ^2) := by
    intro a b
    simp only [pow_two]
    exact (((u a b).mul (u a b)).add ((v a b).mul (v a b))).add
      (contDiffOn_const (c:=κ*κ)).absolutelyContinuousOnInterval
  have l : ∀ x,κ^2≤f x^2+g x^2+κ^2 := fun _ => le_add_of_nonneg_left (by positivity)
  have d := sq_pos_of_pos k
  exact (e.root d l).root (Real.sqrt_pos.mpr d) (fun x => Real.sqrt_le_sqrt (l x))

theorem secant_ac (u : LipschitzWith C.toNNReal X) (h) : LocAC (secant h X) := by
  intro a b
  have l := ((LocAC.lip (shift_lip u h) a b).sub (LocAC.lip u a b)).const_mul h⁻¹
  unfold secant
  simpa only [Pi.sub_apply,inv_mul_eq_div] using l

theorem edge_ac (k : 0<κ) (u : LipschitzWith C.toNNReal X)
    (v : LipschitzWith C.toNNReal V) (i : ContDiff ℝ 1 χ) (h) :
    LocAC (edge κ h χ X V) := fun a b =>
  i.contDiffOn.absolutelyContinuousOnInterval.mul
    (shell_ac k (secant_ac u h) (secant_ac v h) a b)

end Balance
end Material
end Recovery

end

/-! ## Periodic box integrals and their exact mean -/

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

def back (h : ℝ) (f : ℝ → ℝ) (x) := ∫ y in x-h..x,f y

theorem LocInt.prim_ct (e : LocInt f) : Continuous (prim f) :=
  intervalIntegral.continuous_primitive e 0

theorem LocInt.move (e : LocInt f) (a b) :
    prim f b-prim f a=∫ t in a..b,f t :=
  intervalIntegral.integral_interval_sub_left (e 0 b) (e 0 a)

theorem back_eq (e : LocInt f) (h x) : back h f x=prim f x-prim f (x-h) :=
  (e.move _ _).symm

theorem back_ct (e : LocInt f) (h) : Continuous (back h f) := by
  simp only [show back h f=(fun x => prim f x-prim f (x-h)) from funext (back_eq e h)]
  exact e.prim_ct.sub (e.prim_ct.comp (continuous_id.sub continuous_const))

theorem back_loop (p : Periodic f) (h) : Periodic (back h f) := by
  intro x
  rw [back,back,show x+1-h=x-h+1 by ring,←intervalIntegral.integral_comp_add_right f 1]
  simp only [p _]

theorem LocInt.jump (e : LocInt f) (p : Periodic f) (x) :
    prim f (x+1)=prim f x+total f := by
  have r := Function.Periodic.intervalIntegral_add_eq (f:=f) (T:=1) p x 0
  rw [zero_add,←e.move] at r
  exact sub_eq_iff_eq_add'.mp r

theorem back_total (e : LocInt f) (p : Periodic f) (h) :
    total (back h f)=h*total f := by
  let g := fun x => prim f x-x*total f
  have a : Continuous g := e.prim_ct.sub (continuous_id.mul continuous_const)
  have b : Function.Periodic g 1 := by
    intro x
    simp only [g,e.jump p]
    ring
  have j := b.intervalIntegral_add_eq (0-h) 0
  rw [zero_add,show 0-h+1=1-h by ring,←intervalIntegral.integral_comp_sub_right g h] at j
  have k : back h f=fun x => (g x-g (x-h))+h*total f := by
    funext x
    simp only [back_eq e,g]
    ring
  have z : Continuous (fun x => g (x-h)) := a.comp (continuous_id.sub continuous_const)
  have l : Continuous (fun x => g x-g (x-h)) := a.sub z
  rw [k,total,intervalIntegral.integral_add (l.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_sub (a.intervalIntegrable _ _) (z.intervalIntegrable _ _),j,sub_self]
  simp

theorem back_increment (e : LocInt f) (h x) :
    prim (fun y => f (y-h)) x-prim f x=back h f 0-back h f x := by
  rw [back_eq e,back_eq e,show prim (fun y => f (y-h)) x=prim f (x-h)-prim f (0-h) by
    rw [e.move,prim,intervalIntegral.integral_comp_sub_right]]
  rw [show prim f 0=0 by simp [prim]]
  ring

end Balance
end Material
end Recovery

end

/-! ## Integrable spatial work along a moving chord -/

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

def sample (κ h : ℝ) (χ X V : ℝ → ℝ) (x) :=
  (momentum κ h χ X V x*deriv X (x+h)+momentum κ h χ V X x*deriv V (x+h))/h

def work (κ h : ℝ) (χ X V : ℝ → ℝ) (x) :=
  adj h (momentum κ h χ X V) x*deriv X x + adj h (momentum κ h χ V X) x*deriv V x

theorem sensitivity_ct {E : Type*} [TopologicalSpace E] {f g : E → ℝ} (k : 0<κ)
    (a : Continuous f) (b : Continuous g) :
    Continuous (fun z => sensitivity κ (f z) (g z)) :=
  a.div (continuous_const.mul ((shell_cont a b κ).pow 3)) fun z =>
    ne_of_gt (mul_pos (by norm_num) (pow_pos (shell_pos k _ _) _))

theorem momentum_ct (k : 0<κ) (i : Continuous χ) (u : Continuous X) (v : Continuous V) (h) :
    Continuous (momentum κ h χ X V) :=
  i.mul (sensitivity_ct k (secant_cont u h) (secant_cont v h))

theorem momentum_loop (l : Periodic χ) (u : Periodic X) (v : Periodic V) (κ h) :
    Periodic (momentum κ h χ X V) := by
  intro x
  rw [momentum,momentum,l _,Testing.periodic_secant u _ _,Testing.periodic_secant v _ _]

theorem sample_loop (l : Periodic χ) (u : Periodic X) (v : Periodic V) (κ h) :
    Periodic (sample κ h χ X V) := by
  intro x
  simp only [sample,add_right_comm x 1 h,momentum_loop l u v κ h _,momentum_loop l v u κ h _,
    deriv_loop u _,deriv_loop v _]

theorem sample_int (k : 0<κ) (i : Continuous χ)
    (u : LipschitzWith C.toNNReal X) (v : LipschitzWith C.toNNReal V) (h) :
    LocInt (sample κ h χ X V) := by
  intro a b
  have r := momentum_ct k i u.continuous v.continuous h
  have s := momentum_ct k i v.continuous u.continuous h
  exact ((((LocAC.lip u).slope.change h a b).continuousOn_mul r.continuousOn).add
    (((LocAC.lip v).slope.change h a b).continuousOn_mul s.continuousOn)).div_const _

theorem work_int (k : 0<κ) (i : Continuous χ)
    (u : LipschitzWith C.toNNReal X) (v : LipschitzWith C.toNNReal V) (h) :
    LocInt (work κ h χ X V) := by
  intro a b
  have r := adj_cont (momentum_ct k i u.continuous v.continuous h) h
  have s := adj_cont (momentum_ct k i v.continuous u.continuous h) h
  exact (((LocAC.lip u).slope a b).continuousOn_mul r.continuousOn).add
    (((LocAC.lip v).slope a b).continuousOn_mul s.continuousOn)

end Balance
end Material
end Recovery

end

/-! ## Splitting transport into an increment, a derivative and a test term -/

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

theorem secant_has (u : LocAC X) (h) :
    ∀ᵐ x,HasDerivAt (secant h X) ((deriv X (x+h)-deriv X x)/h) x := by
  filter_upwards [u.ae,(measurePreserving_add_right volume h).quasiMeasurePreserving.ae u.ae]
    with x i j
  have a := j.hasDerivAt.comp x ((hasDerivAt_id' x).add_const h)
  rw [mul_one] at a
  exact (a.sub i.hasDerivAt).div_const _

theorem work_split (k : 0<κ) (i : ContDiff ℝ 1 χ)
    (u : LipschitzWith C.toNNReal X) (v : LipschitzWith C.toNNReal V) (h) :
    ∀ᵐ x,work κ h χ X V x=
     (sample κ h χ X V (x-h)-sample κ h χ X V x)+
      deriv (edge κ h χ X V) x-edge κ h (deriv χ) X V x := by
  filter_upwards [secant_has (LocAC.lip u) h,secant_has (LocAC.lip v) h] with x p q
  have z := ((i.differentiable (by decide) x).hasDerivAt.mul (shell_deriv k p q)).deriv
  unfold edge
  erw [z]
  simp only [work,adj,sample,sub_add_cancel,momentum]
  ring

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LocAC.ae
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LocAC.slope
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LocAC.lip
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.shift_lip
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LocAC.root
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LocInt.change
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.shell_deriv
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.shell_ac
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.secant_ac
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.edge_ac
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LocInt.prim_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LocInt.move
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.back_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.back_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.back_loop
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.LocInt.jump
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.back_total
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.back_increment
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.sensitivity_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.momentum_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.momentum_loop
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.sample_loop
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.sample_int
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.work_int
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.secant_has
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.work_split
