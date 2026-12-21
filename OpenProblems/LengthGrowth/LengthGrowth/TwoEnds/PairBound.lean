import LengthGrowth.TwoEnds.ArmControl

/-! # Consequences of the two a priori estimates for the product forcing norm -/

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


def PairBound (Y : PairFields) (B : ℝ) : Prop :=
  Estimate Y.1 B ∧ Estimate Y.2 B

theorem improve_bound {Y : Fields} {A B : ℝ} (h : Estimate Y A) (e : A ≤ B) :
    Estimate Y B := by
  obtain ⟨U,u,v,b⟩ := h
  exact ⟨U,u,v,fun t i => (b t i).trans e⟩

theorem field_bound {Y : Fields} {A : ℝ} (h : Estimate Y A) : ‖Y‖ ≤ A := by
  obtain ⟨U,_,_,b⟩ := h
  have h' (i : Fin 5) := (le_add_of_nonneg_right (norm_nonneg (U 0))).trans (b 0 i)
  have h₀ (i) := (le_add_of_nonneg_right (norm_nonneg Y.2)).trans (h' i)
  rw [Prod.norm_def]
  exact max_le ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (h₀ 0))).mpr h₀)
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (h' 0))

theorem PairBound.norm {Y : PairFields} {A : ℝ} (h : PairBound Y A) : ‖Y‖ ≤ A := by
  rw [Prod.norm_def]
  exact max_le (field_bound h.1) (field_bound h.2)

theorem PairBound.enlarge {Y : PairFields} {A B : ℝ} (h : PairBound Y A) (e : A ≤ B) :
    PairBound Y B := ⟨improve_bound h.1 e,improve_bound h.2 e⟩

theorem PairBound.paths {Y : PairFields} {A : ℝ} (h : PairBound Y A) (k : Meet Y) :
    ∃ f g, Follows Y.1 f ∧ Follows Y.2 g ∧
      (∀ t, 0 ≤ t → MatchLow (f t) (g t)) ∧
      ∀ t, ‖(f t,g t)‖ ≤ A := by
  obtain ⟨⟨f,u,v,r⟩,⟨g,i,j,s⟩⟩ := h
  refine ⟨f,g,⟨u,v⟩,⟨i,j⟩,fun _ ht => k.every ⟨u,v⟩ ⟨i,j⟩ ht,fun t => ?_⟩
  rw [Prod.norm_def]
  exact max_le ((le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans (r t 0))
    ((le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans (s t 0))

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.PairBound.norm
#print axioms LengthGrowth.TwoEnds.PairBound.paths
