import LengthGrowth.LongChords.TimeCoefficients

/-! # The force contribution to the weak velocity on all clock sets -/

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

namespace Equation
open Label Label.Geometry Label.ForceTest Frenet Average Oscillation.Rotor
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {A₁ : Mark → ℝ} {B : ℝ}

open Testing 
variable {F G : ℕ → ℝ → ℝ} {U V₁ : ℝ → ℝ}

theorem mass_reads (_u₁ : Batch ps c C) (n) (i : s∈Icc 0 1) :
    sampleMass (ps n) s=(ps n).mass s :=
  regularized _ ((ps n).within i).1

theorem mass_limit_pos (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (i : s∈Icc 0 1) : 0<m₁ s := by
  have b : 0<bound c M := zero_lt_one.trans_le (frameAt u₁ first 0 s i).large
  exact (one_div_pos.mpr b).trans_le (v₁.positive_mass i)

theorem mass_ct (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) : ContinuousOn m₁ (Icc 0 1) := by
  simpa only [uIcc_of_le zero_le_one] using v₁.clock.ac.continuousOn

def invMass (ps : ∀ n,Flow T (k₁ n) M) (n) (t) := 1/sampleMass (ps n) t

theorem inverse_limit (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) :
    Coefficient (invMass ps) (fun t => 1/m₁ t) := by
  refine ⟨?_,continuousOn_const.div (mass_ct v₁) (fun _ i => (mass_limit_pos v₁ i).ne'),?_,?_⟩
  · intro n
    have h : ContinuousOn (sampleMass (ps n)) (Icc 0 1) :=
      (path (u₁.smooth n)).cm.comp_continuousOn (ps n).lipschitz.1.continuousOn
    exact continuousOn_const.div h (fun t i => (frameAt u₁ first n t i).mass.ne')
  · refine ⟨bound c M,zero_le_one.trans
      (frameAt u₁ first 0 0 (left_mem_Icc.mpr zero_le_one)).large,fun n t i => ?_⟩
    let w := frameAt u₁ first n t i
    rw [invMass,abs_of_pos (one_div_pos.mpr w.mass)]
    exact w.lower
  intro t i
  have d := (v₁.clock.masses u₁.high).tendsto_at i
  exact (tendsto_const_nhds.div d (mass_limit_pos v₁ i).ne').congr'
    (Eventually.of_forall fun n => by simp only [invMass,mass_reads u₁ n i,Pi.div_apply])

def eps (k₁ : ℕ → ℝ) (n : ℕ) (_ : ℝ) := scale (k₁ n)

theorem epsilon_limit (u₁ : Batch ps c C) : Coefficient (eps k₁) (fun _ => 0) := by
  refine ⟨fun _ => continuousOn_const,continuousOn_const,⟨1,zero_le_one,fun n t k => ?_⟩,
    fun _ _ => u₁.little⟩
  let w := frameAt u₁ first n t k
  rw [eps,abs_of_pos w.scale]
  exact w.small
end Equation
end Material
end Recovery

end

/-! ## The divergence terms vanish on all clock sets -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Equation
open Label Label.Geometry Label.ForceTest Frenet Average Oscillation.Rotor
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {A₁ : Mark → ℝ} {B : ℝ}

open Testing 
variable {F G : ℕ → ℝ → ℝ} {U V₁ : ℝ → ℝ}

theorem negligible (a : ∀ n,Integrable (F n) clockVol) (b : Limited F)
    (d : ∀ t∈Icc 0 1,Tendsto (fun n => F n t) atTop (𝓝 0)) :
    Transfer F (fun _ => 0) := by
  refine ⟨⟨a,integrable_zero _ _ _,fun s _ => ?_⟩,b⟩
  obtain ⟨D,_,k⟩ := b
  exact tendsto_integral_of_dominated_convergence (μ:=clockVol.restrict s)
    (fun _ => D) (fun n => (a n).aestronglyMeasurable.restrict) (integrable_const _)
    (fun n => ae_restrict_of_ae (on_clock.mono fun t i => by
      rw [Real.norm_eq_abs];exact k n t i)) (ae_restrict_of_ae (on_clock.mono d))

theorem negl_mul (a : ∀ n,Integrable (F n) clockVol) (b : Limited F)
    (d : Coefficient G (fun _ => 0)) :
    Transfer (fun n t => G n t*F n t) (fun _ => 0) := by
  apply negligible (bounded_product d.source d.bounded a) (d.bounded.mul b)
  obtain ⟨D,_,k⟩ := b
  exact fun t i => squeeze_mul (d.limit t i) (fun n => k n t i)

theorem limit_test (u₁ : Batch ps c C) (a : Continuous A₁) (p : Continuous φ)
    (r : Periodic φ) : Limited (test u₁ A₁ φ) := by
  obtain ⟨K,i,d⟩ := mark_bound a c M
  obtain ⟨L,o,z⟩ := phi_bound p r
  have j := normK_pos T M
  refine ⟨normK T M*(K*L),by positivity,fun n t y => ?_⟩
  have h (x) (k : x∈box c M) (s) : |A₁ x*φ s|≤K*L := by
    rw [abs_mul]
    exact mul_le_mul (d _ k) (z s) (abs_nonneg _) (by linarith)
  apply (test_bound u₁ a p (by positivity) h n y).trans
  exact mul_le_mul_of_nonneg_right (norm_le _ _) (by positivity)

theorem small_test (u₁ : Batch ps c C) (a : Continuous A₁) (p : Continuous φ)
    (r : Periodic φ) :
    Transfer (fun n t => scale (k₁ n)*test u₁ A₁ φ n t) (fun _ => 0) :=
  negl_mul (test_ing u₁ a p) (limit_test u₁ a p r) (epsilon_limit u₁)

theorem small_sq (u₁ : Batch ps c C) (a : Continuous A₁) (p : Continuous φ)
    (r : Periodic φ) :
    Transfer (fun n t => scale (k₁ n)^2*test u₁ A₁ φ n t) (fun _ => 0) := by
  apply ((small_test u₁ a p r).multiply (epsilon_limit u₁)).congr
  · intro n t _
    rw [eps,pow_two,mul_assoc]
  exact Eventually.of_forall fun _ => mul_zero _
end Equation
end Material
end Recovery

end

/-! ## Projected force in the weak velocity with no truncation -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Equation
open Label Label.Geometry Label.ForceTest Frenet Average Oscillation.Rotor
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {A₁ : Mark → ℝ} {B : ℝ}

open Testing 
variable {F G : ℕ → ℝ → ℝ} {U V₁ : ℝ → ℝ}

variable {J : Projection} {Y : ℝ → ℝ → ℝ}

def residualWork (m₁ τ : ℝ → ℝ) (Y₁ Y₂ Y : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (t) :=
  -3*mean*deriv τ t/m₁ t*workAt m₁ Y₁ Y₂ Y φ t

theorem bias_limit (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (h : ContDiff ℝ 1 φ) (l : Periodic φ)
    (j : AxisChoice J Y (limit1 m₁ Y₁ Y₂) (limit2 m₁ Y₁ Y₂)) :
    Transfer (bias u₁ J φ) (residualWork m₁ τ Y₁ Y₂ Y φ) := by
  have a : Transfer (test u₁ (defect J) φ) (fun _ => 0) :=
    ⟨Passage.weak_zero (translation_projection v₁ J φ h.continuous l),
      limit_test u₁ (defect_ct J) h.continuous l⟩
  have b : Transfer (test u₁ (torque J) φ) (fun t => workAt m₁ Y₁ Y₂ Y φ t*deriv τ t) :=
    ⟨projected v₁ h.continuous l j,limit_test u₁ (torque_ct J) h.continuous l⟩
  have q := inverse_limit v₁
  have e := epsilon_limit u₁
  have f := (((a.add (b.scale (3*mean))).add
    (small_sq u₁ (normal_ct J) h.continuous l)).multiply q).scale (-1)
  have i := h.continuous_deriv le_rfl
  have k : Periodic (deriv φ) := actual_deriv_periodic l (h.differentiable (by decide))
  have p := (small_test u₁ (moment_ct J) i k).add
    ((small_sq u₁ (tilt_ct J) i k).multiply e)
  apply (f.sub (p.multiply (q.mul q))).congr
  · intro n t _
    simp only [eps,invMass,bias]
    ring
  refine Eventually.of_forall fun t => ?_
  unfold residualWork
  ring
end Equation
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.mass_reads
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.mass_limit_pos
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.mass_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.inverse_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.epsilon_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.negligible
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.negl_mul
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.limit_test
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.small_test
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.small_sq
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.bias_limit
