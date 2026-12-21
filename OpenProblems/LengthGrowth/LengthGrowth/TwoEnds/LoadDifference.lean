import LengthGrowth.TwoEnds.LoadJet

/-! # Space-time realization of the small spatial family on every continuous interval -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ}


open Quarter
namespace Cut
variable {A s : ℝ}

variable {F : (Fin 4 → ℝ) → ℝ}

variable {f g : ℝ → ℝ → ℝ}

variable {κ μ : ℝ → ℝ}

variable {P Q : Expression}

def Applied (P : Expression) (L : ℝ → ℝ) (T : Fields →L[ℝ] Forcing) : Prop :=
  ∀ Y : Fields, ∀ᵐ t ∂half, ∀ᵐ x ∂half, x < L t →
    T Y t x = P (L t) (lowField Y.1 t) x

theorem Action.onTime {B : ℝ} (U : Action L B P) :
    ∃ T : Fields →L[ℝ] Forcing, ‖T‖ ≤ B * ‖collect‖ ∧ Applied P L T := by
  have b := (norm_nonneg _).trans (U.bound 0)
  obtain ⟨V,v,e⟩ := family U.T U.path b U.bound
  refine ⟨(V.comp collect).restrictScalars ℝ,?_,?_⟩
  · rw [ContinuousLinearMap.norm_restrictScalars]
    exact (V.opNorm_comp_le collect).trans (mul_le_mul_of_nonneg_right v (norm_nonneg _))
  intro Y
  filter_upwards [e (collect Y),collect_ae Y] with t p q
  change ∀ᵐ x ∂half, x < L t → V (collect Y) t x = _
  rw [p,q]
  exact U.formula t (lowField Y.1 t)

theorem Acts.onTime (h : Acts κ P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ L : ℝ → ℝ, Continuous L → (∀ t, R ≤ L t) →
      ∃ T : Fields →L[ℝ] Forcing, ‖T‖ ≤ C * κ R ∧ Applied P L T := by
  obtain ⟨B,b,k⟩ := h
  refine ⟨B * ‖collect‖,mul_nonneg b (norm_nonneg _),fun R hr L c hl => ?_⟩
  obtain ⟨U⟩ := k R hr L c hl
  rw [mul_right_comm B]
  exact U.onTime

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.Action.onTime
#print axioms LengthGrowth.TwoEnds.Cut.Acts.onTime
