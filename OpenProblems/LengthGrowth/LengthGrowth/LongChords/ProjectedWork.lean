import LengthGrowth.LongChords.MovingTraction

/-! # Signed truncations of stress work on the loss clock -/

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

open Dissipation
variable {W₁ W₂ R₀ : ℝ → ℝ} {e₂ m₂ : ℕ → ℝ} {w z₀ : ∀ n,Axis c K (e₂ n) (m₂ n)}
  {F : ℕ → ℝ → ℝ}

def AxisChoice {β : Type} (J : Projection) (V V₁ V₂ : β) :=
  (J=first ∧ V=V₁) ∨ (J=second ∧ V=V₂)

def testWeight (φ R₀ : ℝ → ℝ) (x) := φ x*R₀ x^2

def power (u₁ : Batch ps c C) (J : Projection) (φ : ℝ → ℝ) (n : ℕ) (s) :=
  test u₁ (torque J) φ n s/(ps n).alpha s

theorem alpha_positive (p : Flow T K M) (s) : 0<p.alpha s :=
  div_pos p.span_pos (add_pos_of_pos_of_nonneg zero_lt_one (p.pos_loss _))

theorem power_ct (u₁ : Batch ps c C) (J : Projection) (h : Continuous φ) (n) :
    ContinuousOn (power u₁ J φ n) (Icc 0 1) :=
  (test_ct u₁ (torque_ct J) h n).div (ps n).alpha_ct (fun s _ => (alpha_positive _ s).ne')

theorem power_eq (u₁ : Batch ps c C) (J : Projection) (h : Continuous φ) (l : Periodic φ)
    (n s k) :
    power u₁ J φ n s =
      pair (testWeight φ (frameAt u₁ first n s k).root) (traction (frameAt u₁ J n s k)) := by
  rw [power,read_test u₁ J (torque_ct J) h l n s k,mul_div_cancel_left₀ _ (alpha_positive _ s).ne']
  apply intervalIntegral.integral_congr
  intro x _
  have b : (frameAt u₁ first n s k).root=(frameAt u₁ J n s k).root := rfl
  simp only [weighted,Function.comp_apply,torque_mark u₁ J n s k,testWeight,traction,b]
  ring

theorem power_bound (u₁ : Batch ps c C) (J : Projection)
    (h : Continuous φ) (l : Periodic φ) :
    ∃ B : ℝ,∀ n s,s∈Icc 0 1 → (ps n).alpha s*(power u₁ J φ n s)^2≤B := by
  obtain ⟨H,e,k⟩ := mark_bound (torque_ct J) c M
  obtain ⟨L,r,y⟩ := phi_bound h l
  refine ⟨(amp T M*(H*L))^2,?_⟩
  intro n s i
  have v := test_bound u₁ (torque_ct J) h (B:=H*L) (by positivity) (fun z j x => by
    rw [abs_mul]
    exact mul_le_mul (k z j) (y x) (abs_nonneg _) (by linarith)) n i
  have a := alpha_positive (ps n) s
  rw [mul_assoc] at v
  have d := pow_le_pow_left₀ (abs_nonneg _) v 2
  rw [sq_abs,mul_pow,Real.sq_sqrt a.le] at d
  unfold power
  field_simp
  linarith only [d]
end Equation
end Material
end Recovery

end

/-! ## Convergence of every signed truncation of the projected work -/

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

open Dissipation
variable {W₁ W₂ R₀ : ℝ → ℝ} {e₂ m₂ : ℕ → ℝ} {w z₀ : ∀ n,Axis c K (e₂ n) (m₂ n)}
  {F : ℕ → ℝ → ℝ}

variable {J : Projection} {U : ℝ → ℝ → ℝ}

def workAt (m₁ : ℝ → ℝ) (Y₁ Y₂ U : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (s) :=
  pair (testWeight φ (limitRoot m₁ Y₁ Y₂ s)) (deriv (U s))

theorem power_limit (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (h : Continuous φ) (l : Periodic φ)
    (j : AxisChoice J U (limit1 m₁ Y₁ Y₂) (limit2 m₁ Y₁ Y₂)) (i : s∈Icc 0 1)
    (d : ∀ n,(ps n).loss ((ps n).phys s)≤D) :
    Tendsto (fun n => power u₁ J φ n s) atTop (𝓝 (workAt m₁ Y₁ Y₂ U φ s)) := by
  have p := v₁.paired i (fun _ => i) tendsto_const_nhds d
  have k (n) : (frameAt u₁ first n s i).cost≤D := (frame_cost u₁ n s i).trans_le (d n)
  obtain ⟨a,b⟩ := slice_regular p k
  have z := (fixed h).mul (p.sample.root.pow 2)
  simp only [power_eq u₁ J h l _ _ i,workAt]
  rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact traction_limit p.one a k z
  exact traction_limit p.two b (fun n => k n) z

def truncate (B x : ℝ) := max (-B) (min B x)

theorem truncate_ct (B) : Continuous (truncate B) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem truncate_size (b : 0≤B) (x) : dist (truncate B x) 0≤B := by
  rw [Real.dist_eq,sub_zero,abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem power_clipped (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (h : Continuous φ) (l : Periodic φ)
    (j : AxisChoice J U (limit1 m₁ Y₁ Y₂) (limit2 m₁ Y₁ Y₂)) (b : 0≤B) :
    Integrable (fun s => truncate B (workAt m₁ Y₁ Y₂ U φ s)*deriv τ s) clockVol ∧
    ∀ S : Set ℝ,MeasurableSet S →
      Tendsto (fun n => ∫ s in S,truncate B (power u₁ J φ n (trim s))*weights ps n s ∂clockVol)
        atTop (𝓝 (∫ s in S,truncate B (workAt m₁ Y₁ Y₂ U φ s)*deriv τ s ∂clockVol)) := by
  apply v₁.clock.pass (Z₀:=fun n s => truncate B (power u₁ J φ n (trim s)))
    (V₀:=fun t => truncate B (workAt m₁ Y₁ Y₂ U φ t)) (C:=B) _
    (fun n => (truncate_ct _).comp ((power_ct u₁ J h n).comp_continuous trim_ct trim_mem))
  refine ⟨fun n t => (ps n).speed_bounds (trim t),fun _ _ => truncate_size b _,?_⟩
  intro t r d k o e
  have w := power_limit (v₁.subsequence o) h l j (trim_mem t)
    (fun n => (ps (k n)).loss_bound d (e n))
  exact ((truncate_ct B).tendsto _).comp w
end Equation
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.alpha_positive
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.power_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.power_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.power_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.power_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.truncate_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.truncate_size
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.power_clipped
