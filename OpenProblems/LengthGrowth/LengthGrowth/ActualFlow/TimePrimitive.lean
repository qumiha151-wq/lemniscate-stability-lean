import LengthGrowth.ActualFlow.TimeLadderBase
import LengthGrowth.ActualFlow.TimeAlgebra

/-! Spatial constants, coordinate, primitive, and shifts of the spatial
derivative order at fixed time regularity. All spatial statements hold
on the closed unit interval. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join.Ladder

set_option maxHeartbeats 200000

variable {n k : ℕ} {f : ℝ → ℝ → ℝ}

theorem const (n k : ℕ) (c : ℝ) : Ladder n k (fun _ _ => c) := by
  induction k generalizing c with
  | zero => exact TimeReg.const n c
  | succ k ih =>
    refine Ladder.of_step (f := fun _ _ => c) (g := fun _ _ => 0)
      (TimeReg.const n c) ?_ (ih 0)
    intro _ _ z _
    exact (hasDerivAt_const z c).hasDerivWithinAt

theorem uniform {l : ℝ → ℝ} (hl : TimeReg n (fun t _ => l t)) (k : ℕ) :
    Ladder n k (fun t _ => l t) := by
  cases k with
  | zero => exact hl
  | succ k =>
    refine Ladder.of_step (f := fun t _ => l t) (g := fun _ _ => 0) hl ?_ (const n k 0)
    intro t _ z _
    exact (hasDerivAt_const z (l t)).hasDerivWithinAt

theorem coord (n k : ℕ) : Ladder n k (fun _ z => z) := by
  cases k with
  | zero => exact TimeReg.static n continuous_id
  | succ k =>
    refine Ladder.of_step (f := fun _ z => z) (g := fun _ _ => 1)
      (TimeReg.static n continuous_id) ?_ (const n k 1)
    intro _ _ z _
    exact (hasDerivAt_id' z).hasDerivWithinAt

theorem primitive_succ (h : Ladder n k f) :
    Ladder n (k+1) (fun t z => ∫ y in (0:ℝ)..z, f t y) := by
  refine Ladder.of_step (g := f) h.base.primitive ?_ h
  intro t ht z hz
  let F (y : ℝ) := f t (max 0 (min y 1))
  have hc : Continuous F := (h.base.base ht le_rfl).comp_continuous
    (f := fun y : ℝ => (t,max 0 (min y 1))) (by fun_prop)
    (fun _ => ⟨⟨le_rfl,le_rfl⟩,le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩)
  have he (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : F y = f t y := by
    unfold F
    rw [min_eq_left hy.2,max_eq_right hy.1]
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 z)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [← he z hz]
  apply hd.hasDerivWithinAt.congr_of_mem _ hz
  intro x hx
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hx.1] at hy
  exact (he y (Icc_subset_Icc_right hx.2 hy)).symm

theorem primitive (h : Ladder n k f) :
    Ladder n k (fun t z => ∫ y in (0:ℝ)..z, f t y) :=
  h.primitive_succ.down

theorem one (h : Ladder n k f) : Ladder n k (fun t _ => f t 1) :=
  uniform h.base.one k

theorem shift (h : ∀ k, Ladder n k f) (i k : ℕ) :
    Ladder n k (stripJet f i) := by
  induction i generalizing k with
  | zero =>
    rw [stripJet_zero]
    exact h k
  | succ i ih =>
    obtain ⟨g,hd,hg⟩ := (ih (k+1)).step
    apply hg.congr
    intro t ht z hz
    rw [stripJet,iteratedDerivWithin_succ]
    exact ((hd t ht z hz).derivWithin (uniqueDiffOn_Icc_zero_one z hz)).symm

#print axioms const
#print axioms uniform
#print axioms coord
#print axioms primitive_succ
#print axioms primitive
#print axioms one
#print axioms shift

end LengthGrowth.RotatingFront.Rows.Join.Ladder
