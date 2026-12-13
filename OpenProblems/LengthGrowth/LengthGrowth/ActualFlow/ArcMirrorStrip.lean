import LengthGrowth.ActualFlow.ArcMirrorSmooth

/-! Apply the reflection extension to a single smooth arc or to a time
slice of a strip. The same formula also identifies all spatial jets. -/

noncomputable section
open Set
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Join

theorem arcReflect_of_contDiffOn {f : ℝ → ℝ} (h : ContDiffOn ℝ ∞ f (Icc 0 1))
    (h₀ : ∀ n : ℕ, Even n → iteratedDerivWithin n f (Icc (0:ℝ) 1) 0 = 0)
    (h₁ : ∀ n : ℕ, Odd n → iteratedDerivWithin n f (Icc (0:ℝ) 1) 1 = 0) :
    ContDiff ℝ ∞ (arcReflect f) ∧ ∀ n : ℕ,
      iteratedDeriv n (arcReflect f) = arcMirror n (iteratedDerivWithin n f (Icc (0:ℝ) 1)) := by
  let F := fun n => iteratedDerivWithin n f (Icc (0:ℝ) 1)
  have hd (n : ℕ) (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (F n) (F (n+1) z) (Icc 0 1) z := by
    unfold F
    rw [iteratedDerivWithin_succ]
    have he := (contDiffOn_iff_continuousOn_differentiableOn_deriv
      (n := (⊤ : ℕ∞)) uniqueDiffOn_Icc_zero_one).mp h
    exact (he.2 n (ENat.natCast_lt_top n) z hz).hasDerivWithinAt
  have he := And.intro (arcReflect_smooth hd h₀ h₁) (arcReflect_jet hd h₀ h₁)
  simpa only [F,iteratedDerivWithin_zero] using he

theorem arcReflect_of_strip {a T : ℝ} {f : ℝ → ℝ → ℝ} (h : ∀ n, Strip a T n true false f)
    {t : ℝ} (ht : t ∈ Icc a T) :
    ContDiff ℝ ∞ (arcReflect (f t)) ∧ ∀ n : ℕ,
      iteratedDeriv n (arcReflect (f t)) = arcMirror n (stripJet f n t) := by
  have hd (n : ℕ) (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (stripJet f n t) (stripJet f (n+1) t z) (Icc 0 1) z :=
    (h (n+1)).has_jet (Nat.lt_succ_self n) t ht z hz
  have h₀ (n : ℕ) (he : Even n) : stripJet f n t 0 = 0 :=
    ((h n).jet le_rfl).base.left (by simp [he]) t ht
  have h₁ (n : ℕ) (ho : Odd n) : stripJet f n t 1 = 0 :=
    ((h n).jet le_rfl).base.right (by simp [Nat.not_even_iff_odd.mpr ho]) t ht
  have he := And.intro (arcReflect_smooth (F := fun n => stripJet f n t) hd h₀ h₁)
    (arcReflect_jet (F := fun n => stripJet f n t) hd h₀ h₁)
  simpa only [stripJet_zero] using he

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.arcReflect_of_contDiffOn
#print axioms LengthGrowth.RotatingFront.Rows.Join.arcReflect_of_strip

