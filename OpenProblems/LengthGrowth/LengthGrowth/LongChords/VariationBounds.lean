import LengthGrowth.LongChords.ChordGradient

/-! # Quadratic estimates and weak pairing with the force -/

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

theorem control_integral (a : Phase.Sq 1 f) (b : Phase.Sq 1 g) (δ L χ) :
    IntervalIntegrable (fun x => controlSq δ L χ (f x) (g x)) volume 0 1 :=
  intervalIntegrable_const.add ((a.2.add b.2).const_mul _)

theorem control_energy (a : Phase.Sq 1 f) (b : Phase.Sq 1 g) (δ L χ) :
    total (fun x => controlSq δ L χ (f x) (g x))=
      3*intercept δ L^2+3*multiplier δ χ^2*(energy₁ f+energy₁ g) := by
  unfold controlSq energy₁ total
  rw [intervalIntegral.integral_add intervalIntegrable_const ((a.2.add b.2).const_mul _),
    intervalIntegral.integral_const,sub_zero,one_smul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add a.2 b.2]

theorem square_control {S : ℝ → ℝ} (a : IntervalIntegrable S volume 0 1)
    (i : Measurable f) (p : ∀ x∈Icc 0 1,f x^2≤S x) :
    Phase.Sq 1 f ∧ energy₁ f≤total S := by
  have j := int_one.mp a
  have q : Integrable (fun x => f x^2) clockVol := by
    apply j.mono' (i.pow_const 2).aestronglyMeasurable
    filter_upwards [on_clock] with x k
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact p x k
  refine ⟨⟨int_one.mpr ?_,int_one.mpr q⟩,?_⟩
  · apply ((integrable_const (1:ℝ)).add q).mono' i.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs]
    change |f x|≤1+f x^2
    nlinarith only [sq_nonneg (|f x|-1/2),sq_abs (f x)]
  rw [energy₁,integral_one,integral_one]
  exact integral_mono_ae q j (on_clock.mono p)

theorem adj_cap {L : NNReal} (i : LipschitzWith L χ) (p : 0<h) (x) :
    |adj h χ x|≤L := by
  have e := i.dist_le_mul (x-h) x
  rw [Real.dist_eq,Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos p] at e
  rwa [adj,abs_div,abs_of_pos p,div_le_iff₀ p]

end Balance
end Material
end Recovery

end

/-! ## Bounds for the finite chord gradient in the velocity pairing -/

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

theorem adj_control (k : 0<κ) (p : 0<h) {L : NNReal} (i : LipschitzWith L χ)
    (l : Periodic χ) (X V : ℝ → ℝ) (x) :
    adj h (momentum κ h χ X V) x^2≤
      controlSq (√κ) L χ (adj h (secant h X) x) (adj h (secant h V) x) := by
  have v (u w) : √κ≤shell κ u w := by simpa only [abs_of_pos k] using floor_shell κ u w
  rw [adj_step k]
  exact control_sq (Real.sqrt_pos.mpr k) (v _ _) (v _ _) (adj_cap i p _) (periodic_size i.continuous l _)

theorem adj_energy (k : 0<κ) (p : 0<h) {L : NNReal} (i : LipschitzWith L χ) (l : Periodic χ)
    (a : ∀ x,DifferentiableAt ℝ X x) (b : ∀ x,DifferentiableAt ℝ V x)
    (c : Continuous (deriv X)) (e : Continuous (deriv V)) (u : Periodic X) (v : Periodic V)
    (r : Phase.AC2 1 (deriv X)) (s : Phase.AC2 1 (deriv V)) :
    energy₁ (adj h (momentum κ h χ X V))≤
      3*intercept (√κ) L^2+3*multiplier (√κ) χ^2*
        (energy₁ (deriv (deriv X))+energy₁ (deriv (deriv V))) := by
  have j := (show Differentiable ℝ X from a).continuous
  have o := (show Differentiable ℝ V from b).continuous
  have y := ct_sq (adj_cont (secant_cont j h) h)
  have z := ct_sq (adj_cont (secant_cont o h) h)
  have m := (square_control (control_integral y z (√κ) L χ)
    (adj_cont (momentum_ct k i.continuous j o h) h).measurable
      (fun x _ => adj_control k p i l X V x)).2
  rw [control_energy y z] at m
  exact m.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (second_sq a u c r p) (second_sq b v e s p)) (by positivity)))

end Balance
end Material
end Recovery

end

/-! ## Pointwise convergence as regularization is removed -/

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

theorem variation_meas (κ) (i : ContDiff ℝ 1 χ) (u : Continuous f) (v : Continuous g) :
    Measurable (variation κ χ f g) := by
  have z {a b : ℝ → ℝ} (p : Continuous a) (q : Continuous b) :=
    (shell_cont p q κ).measurable
  have e := z u v
  have j {a b : ℝ → ℝ} (p : Continuous a) (q : Continuous b) :
      Measurable (fun x => coeff κ (a x) (b x) (a x) (b x)) := by
    have m := z p q
    exact (p.measurable.add p.measurable).div
      ((m.add m).mul ((m.pow_const 2).add (m.pow_const 2)))
  have y : Measurable (fun x => factor κ (f x) (g x) (f x) (g x)) :=
    (u.measurable.mul (((e.pow_const 2).add (e.mul e)).add (e.pow_const 2))).div
      ((measurable_const.mul (e.pow_const 3)).mul (e.pow_const 3))
  have a : Measurable (fun x => sensitivity κ (f x) (g x)) :=
    u.measurable.div (measurable_const.mul (e.pow_const 3))
  have b : Measurable (fun x => col κ (f x) (g x) (f x) (g x)) :=
    (measurable_const.div (measurable_const.mul (e.pow_const 3))).sub (y.mul (j u v))
  have c : Measurable (fun x => side κ (f x) (g x) (f x) (g x)) := (y.mul (j v u)).neg
  exact ((i.continuous_deriv le_rfl).measurable.mul a).add (i.continuous.measurable.mul
    ((b.mul (measurable_deriv f)).add (c.mul (measurable_deriv g))))

theorem variation_control (p : 0<δ) (k : ∀ x∈Icc 0 1,δ≤shell κ (f x) (g x))
    {L : NNReal} (j : ContDiff ℝ 1 χ) (i : LipschitzWith L χ) (l : Periodic χ)
    (u : Continuous f) (v : Continuous g) (a : Phase.AC2 1 f) (b : Phase.AC2 1 g) :
    Phase.Sq 1 (variation κ χ f g) ∧ energy₁ (variation κ χ f g)≤
      3*intercept δ L^2+3*multiplier δ χ^2*(energy₁ (deriv f)+energy₁ (deriv g)) := by
  rw [←control_energy a.sq b.sq]
  apply square_control (control_integral a.sq b.sq δ L χ) (variation_meas κ j u v)
  intro x h
  have m : |deriv χ x|≤L := by
    rw [←Real.norm_eq_abs]
    exact norm_deriv_le_of_lipschitz i
  exact control_sq p (k x h) (k x h) m (periodic_size i.continuous l x)

theorem variation_point (p : 0<shell 0 (f x) (g x)) (χ) :
    Tendsto (fun κ => variation κ χ f g x) (𝓝[>] 0) (𝓝 (variation 0 χ f g x)) := by
  have v : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨i,j⟩ := col_lim v tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds p p
  exact ((sens_lim v tendsto_const_nhds tendsto_const_nhds p).const_mul _).add
    (((i.mul_const _).add (j.mul_const _)).const_mul _)

end Balance
end Material
end Recovery

end

/-! ## The weak limit of the chord force at fixed regularization -/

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

structure AxisPair (X V : ℝ → ℝ) : Prop where
  one : ∀ x,DifferentiableAt ℝ X x
  two : ∀ x,DifferentiableAt ℝ V x
  first : Continuous (deriv X)
  second : Continuous (deriv V)
  left : Periodic X
  right : Periodic V
  xgrad : Phase.AC2 1 (deriv X)
  ygrad : Phase.AC2 1 (deriv V)

theorem AxisPair.flip (d : AxisPair X V) : AxisPair V X :=
  ⟨d.two,d.one,d.second,d.first,d.right,d.left,d.ygrad,d.xgrad⟩

theorem Moving.axes (d : Moving C K m α R₀ W₁ W₂ X V L₁) : AxisPair X V :=
  ⟨d.first,d.second,d.cx,d.cy,d.space.left,d.space.right,d.sq.1,d.sq.2⟩

def linearCost (δ L : ℝ) (χ X V : ℝ → ℝ) :=
  3*intercept δ L^2+3*multiplier δ χ^2*
    (energy₁ (deriv (deriv X))+energy₁ (deriv (deriv V)))

theorem variation_size (d : AxisPair X V) (p : 0<δ)
    (k : ∀ x∈Icc 0 1,δ≤shell κ (deriv X x) (deriv V x))
    {L : NNReal} (j : ContDiff ℝ 1 χ) (i : LipschitzWith L χ) (l : Periodic χ) :
    Phase.Sq 1 (variation κ χ (deriv X) (deriv V)) ∧
    energy₁ (variation κ χ (deriv X) (deriv V))≤linearCost δ L χ X V :=
  variation_control p k j i l d.first d.second d.xgrad d.ygrad

theorem AxisPair.momentum (d : AxisPair X V) (k : 0<κ) (j : Continuous χ) (h) :
    Phase.Sq 1 (adj h (Balance.momentum κ h χ X V)) :=
  ct_sq (adj_cont (momentum_ct k j (show Differentiable ℝ X from d.one).continuous
    (show Differentiable ℝ V from d.two).continuous h) h)

theorem adj_weak (d : AxisPair X V) (k : 0<κ) {L : NNReal}
    (j : ContDiff ℝ 1 χ) (i : LipschitzWith L χ) (l : Periodic χ) (a : Phase.Sq 1 R) :
    Tendsto (fun h => pair (adj h (momentum κ h χ X V)) R)
      (𝓝[>] 0) (𝓝 (-pair (variation κ χ (deriv X) (deriv V)) R)) := by
  have z (x) (_ : x∈Icc (0:ℝ) 1) : √κ≤shell κ (deriv X x) (deriv V x) := by
    simpa only [abs_of_pos k] using floor_shell κ (deriv X x) (deriv V x)
  have g := (variation_size d (Real.sqrt_pos.mpr k) z j i l).1
  let f := variation κ χ (deriv X) (deriv V)
  have e : Phase.Sq 1 (fun x => -f x) :=
    ⟨g.1.neg,by simp only [neg_sq];exact g.2⟩
  rw [show -pair f R=pair (fun x => -f x) R by simp [pair,neg_mul]]
  apply weak_limit (K:=linearCost (√κ) L χ X V)
    (Eventually.of_forall (d.momentum k j.continuous)) a
    (small_pos.mono fun h y => adj_energy k y.1 i l d.one d.two d.first d.second d.left d.right
      d.xgrad d.ygrad) e
  filter_upwards [on_clock,ae_restrict_of_ae d.xgrad.1.ae_differentiableAt,
    ae_restrict_of_ae d.ygrad.1.ae_differentiableAt] with x q b c
  exact adj_point k j d.one d.two d.first d.second (b (Icc_subset_uIcc q)) (c (Icc_subset_uIcc q))

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.control_integral
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.control_energy
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.square_control
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.adj_cap
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.adj_control
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.adj_energy
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.variation_meas
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.variation_control
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.variation_point
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.AxisPair.flip
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Moving.axes
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.variation_size
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.AxisPair.momentum
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.adj_weak
