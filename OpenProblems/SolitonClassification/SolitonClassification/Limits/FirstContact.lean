import SolitonClassification.Limits.SlowMotion

/-! # A first low-stress point partitions an interval without counting interfaces -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem first_low {w : ℝ → ℝ} (c : Continuous w) {η s t : ℝ}
    (a : ∃ y∈Icc s t, w y≤η) :
    ∃ x∈Icc s t, w x≤η ∧ (s=x ∨ ∀ y∈Icc s x, η≤w y) := by
  obtain ⟨y,i,j⟩ := a
  have k := (isCompact_Icc (a:=s) (b:=t)).inter_right (isClosed_le c (continuous_const (y:=η)))
  obtain ⟨x,⟨m,g⟩,h⟩ := k.exists_isMinOn
    ⟨y,(show y∈Icc s t ∩ {u|w u≤η} from ⟨i,j⟩)⟩ continuous_id.continuousOn
  refine ⟨x,m,g,?_⟩
  rcases m.1.eq_or_lt with l|l
  · exact .inl l
  right
  have f : ∀ z∈Ico s x, η≤w z := by
    intro z hz
    by_contra! u
    have e : x≤z := h (show z∈Icc s t ∩ {u|w u≤η} from
      ⟨⟨hz.1,hz.2.le.trans m.2⟩,u.le⟩)
    exact hz.2.not_ge e
  have d : closure (Ico s x) ⊆ {z | η≤w z} :=
    closure_minimal (fun _ u => f _ u) (isClosed_le continuous_const c)
  rw [closure_Ico l.ne] at d
  exact fun _ u => d u

/-- P s t e records a certified error at most e on a half-open arc. -/
structure ArcEstimate (P : ℝ → ℝ → ℝ → Prop) : Prop where
  zero : ∀ x, P x x 0
  add : ∀ ⦃s x t b d⦄, s≤x → x≤t → P s x b → P x t d → P s t (b+d)
  mono : ∀ ⦃s t b d⦄, s≤t → P s t b → b≤d → P s t d

def increment (f : ℝ → ℝ) (s t e : ℝ) := |f t-f s| ≤ e

theorem increment_estimate (f : ℝ → ℝ) : ArcEstimate (increment f) := by
  refine ⟨fun x => by simp [increment],?_,fun _ _ _ _ _ p j => le_trans p j⟩
  intro s x t b d _ _ i j
  exact (abs_sub_le (f t) (f x) (f s)).trans ((add_le_add j i).trans_eq (add_comm _ _))

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.first_low
#print axioms ClosedSimilarity.Limits.increment_estimate
