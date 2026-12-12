import LengthGrowth.ActualFlow.StripForcing
import LengthGrowth.ActualFlow.StripSeries
import LengthGrowth.ActualFlow.StripDeriv

/-! Bootstrap on positive time windows. Each step begins on a slightly
larger window. All spatial orders are obtained, with the endpoint
conditions required for odd reflection at zero and even reflection at one. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a T : ℝ} {n : ℕ} {i j k m : Bool} {f g : ℝ → ℝ → ℝ}

variable {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {R ω₀ : ℝ} {l : ℝ → ℝ}

open scoped ContDiff
namespace UnitFlow

variable (h : UnitFlow R ω₀ l W Q)
include h

theorem strip_all (ha : 0 < a) (ht : a ≤ T) (n : ℕ) :
    Strip a T n true false (fun t => W t 0) ∧
    Strip a T n false true (fun t => W t 1) := by
  induction n generalizing a with
  | zero =>
    exact ⟨⟨h.weak.c₀.continuousOn,fun _ _ he => (h.mode_ends (ha.le.trans he.1)).1,
      by simp⟩,⟨h.weak.c₁.continuousOn,by simp,
      fun _ _ he => (h.mode_ends (ha.le.trans he.1)).2⟩⟩
  | succ n ih =>
    have hs : 0 < a/2 := by positivity
    have hu : a/2 < a := by linarith
    obtain ⟨hw,hp⟩ := ih hs (hu.le.trans ht)
    exact h.strip_series ha ht (n+1)
      (h.mode_gain_sum hs hu ht (n+1) (h.strip_forcing hs hw hp))

theorem space_smooth {t : ℝ} (ht : 0 < t) : ContDiffOn ℝ ∞ (W t 0) (Icc (0:ℝ) 1) := by
  apply contDiffOn_infty.mpr
  intro m
  exact (h.strip_all ht le_rfl m).1.contDiff ⟨le_rfl,le_rfl⟩

theorem space_continuous (ha : 0 < a) (ht : a ≤ T) (n : ℕ) :
    ContinuousOn (Function.uncurry (stripJet (fun t => W t 0) n)) (Icc a T ×ˢ Icc 0 1) :=
  ((h.strip_all ha ht n).1.jet (le_refl n)).base.cont

theorem space_deriv (ha : 0 < a) (ht : a ≤ T) (n : ℕ) :
    StripLink a T (stripJet (fun t => W t 0) n) (stripJet (fun t => W t 0) (n+1)) :=
  (h.strip_all ha ht (n+1)).1.has_jet (lt_add_one n)

theorem space_ends {t : ℝ} (ht : 0 < t) (n : ℕ) :
    stripJet (fun t => W t 0) (2*n) t 0 = 0 ∧
    stripJet (fun t => W t 0) (2*n+1) t 1 = 0 := by
  have he := ((h.strip_all ht le_rfl (2*n)).1.jet (le_refl (2*n))).base
  have ho := ((h.strip_all ht le_rfl (2*n+1)).1.jet (le_refl (2*n+1))).base
  exact ⟨he.left (by simp) t ⟨le_rfl,le_rfl⟩,ho.right (by simp) t ⟨le_rfl,le_rfl⟩⟩

end UnitFlow

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.space_smooth
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.space_ends
