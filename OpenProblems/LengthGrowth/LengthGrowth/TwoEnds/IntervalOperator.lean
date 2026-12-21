import LengthGrowth.TwoEnds.ClassicalRows

/-! # Low-jet operator estimates for both linearized differences on a finite interval -/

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

variable {v : ℝ → ℝ} {d : LowJet}

theorem Represents.exact_eq (e : Represents A d v) (h : Matching.Front a) (hA : 1 ≤ A) :
    ∀ᵐ x ∂half, x < A → exactPart a A d x = Complex.ofReal
      (anchoredLinear (truncated a A) v x - farOperator a.w v x) := by
  have p := e.row_eq (mixed_truncated h hA).1 a.w
  rw [(truncation_germ a hA).deriv_eq,a.k_first] at p
  exact p

theorem Represents.uncut_eq (e : Represents A d v) (h : Matching.Front a) (hA : 1 ≤ A) :
    ∀ᵐ x ∂half, x < A → uncutRow a A d x =
      Complex.ofReal (anchoredLinear (truncated a A) v x - anchoredLinear a.k v x) := by
  have b := e.row_eq h.origin.1 a.w
  rw [a.k_first] at b
  filter_upwards [b,e.exact_eq h hA,half_pos] with x p q hx j
  rw [uncutRow,q j,← full_eq h d hx.le,p j,← Complex.ofReal_sub,sub_sub_sub_cancel_right]

def OnInterval (P : Expression) (κ : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ A, 1 ≤ A → ∃ T : LowJet →L[ℂ] H, ‖T‖ ≤ C * κ A ∧
    ∀ d, ∀ᵐ x ∂half, x < A → T d x = P A d x

theorem Acts.interval (h : Acts κ P) : OnInterval P κ := by
  obtain ⟨C,c,k⟩ := h
  refine ⟨C,c,fun A hA => ?_⟩
  obtain ⟨U⟩ := k A hA (fun _ => A) continuous_const (fun _ => le_rfl)
  exact ⟨U.T 0,U.bound 0,U.formula 0⟩

theorem spatial_estimates (h : Matching.Front a) :
    OnInterval (uncutRow a) damp ∧ OnInterval (changeRow a) damp :=
  ⟨(uncut_small h).interval,(change_small h).interval⟩

theorem linearized_estimate (h : Matching.Front a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A, 1 ≤ A →
      ∃ T : LowJet →L[ℂ] H, (∀ d, ‖T d‖ ≤ C * damp A * ‖d‖) ∧
        ∀ d v, Represents A d v → ∀ᵐ x ∂half, x < A →
          T d x = Complex.ofReal (anchoredLinear (truncated a A) v x - anchoredLinear a.k v x) := by
  obtain ⟨C,c,k⟩ := (spatial_estimates h).1
  refine ⟨C,c,fun A hA => ?_⟩
  obtain ⟨T,b,f⟩ := k A hA
  refine ⟨T,T.le_of_opNorm_le b,fun d v r => ?_⟩
  filter_upwards [f d,r.uncut_eq h hA] with x hx he k
  exact (hx k).trans (he k)

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.Represents.exact_eq
#print axioms LengthGrowth.TwoEnds.Cut.spatial_estimates
#print axioms LengthGrowth.TwoEnds.Cut.linearized_estimate
