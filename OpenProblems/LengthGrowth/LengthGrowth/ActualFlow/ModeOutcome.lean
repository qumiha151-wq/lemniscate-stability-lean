import LengthGrowth.ActualFlow.ModeSecond

/-! The fixed weak solution has a continuous representative for the
second derivative at all strictly positive times, including one-sided
spatial derivatives at the two ends. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {u v : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {T R ω : ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable {l : ℝ → ℝ}

theorem UnitFlow.mode_agree (h : UnitFlow R ω l W Q) :
    ∀ᵐ t ∂half, EqOn (modeSecond W t) (W t 2) (Icc 0 1) := by
  filter_upwards [half_pos,h.weak.space] with t ht hs
  rw [show lengthAt 1 0 t = 1 by simp [lengthAt]] at hs
  have he : EqOn (modeSecond W t) (W t 2) (Ioo 0 1) := by
    intro z hz
    have hd := (h.mode_second ht (Ioo_subset_Icc_self hz)).hasDerivAt
      (Icc_mem_nhds hz.1 hz.2)
    exact hd.unique (hs.d₁ z hz)
  have hc : Continuous (modeSecond W t) :=
    continuousOn_univ.mp
      ((h.mode_second_cont ht le_rfl).comp ((continuous_const (y := t)).prodMk (show Continuous (fun x : ℝ => x) from continuous_id)).continuousOn
        (fun _ hx => ⟨⟨le_rfl,le_rfl⟩,hx⟩))
  simpa only [closure_Ioo zero_ne_one] using he.closure hc hs.c₂

theorem mode_exists :
    ∃ ω : ℝ, 0 < ω ∧ ω < 1/8 ∧ ∀ᶠ R : ℝ in atTop, 2 ≤ R ∧
      ∃ (l : ℝ → ℝ) (W : ℝ → Fin 5 → ℝ → ℝ) (Q D : ℝ → ℝ → ℝ),
        UnitFlow R ω l W Q ∧
        (∀ᵐ t ∂half, EqOn (D t) (W t 2) (Icc 0 1)) ∧
        (∀ a T : ℝ, 0 < a → a ≤ T →
          ContinuousOn (Function.uncurry D) (Icc a T ×ˢ (univ : Set ℝ))) ∧
        (∀ t, 0 < t → W t 0 0 = 0 ∧ D t 0 = 0 ∧ W t 1 1 = 0 ∧
          ∀ z ∈ Icc (0:ℝ) 1, HasDerivAt (W t 0) (W t 1 z) z ∧
            HasDerivWithinAt (W t 1) (D t z) (Icc 0 1) z) := by
  obtain ⟨ω,hw,hu,h⟩ := unit_flow_exists
  refine ⟨ω,hw,hu,?_⟩
  filter_upwards [h] with R hr
  obtain ⟨hb,l,W,Q,hs⟩ := hr
  refine ⟨hb,l,W,Q,modeSecond W,hs,hs.mode_agree,fun _ _ => hs.mode_second_cont,?_⟩
  intro t ht
  obtain ⟨h₀,h₁⟩ := hs.mode_ends ht.le
  exact ⟨h₀,mode_second_zero W t,h₁,
    fun z hz => ⟨hs.mode_slope ht.le z,hs.mode_second ht hz⟩⟩

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.mode_exists
