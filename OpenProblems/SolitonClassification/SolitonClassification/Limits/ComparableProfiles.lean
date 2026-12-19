import SolitonClassification.Limits.ComparablePeaks
import SolitonClassification.Limits.ShortIsPure

/-! # A fixed maximum stress and a sign determine the entire one-cycle phase state -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem same_single {p' : ℕ → Profile} {Y' W' : ℝ → ℂ}
    (a' : Convergence (fun n => (p' n).slow) Y' W')
    (j : ∀ n, (p n).TwoRoots) (j' : ∀ n, (p' n).TwoRoots)
    (g : ∀ n, (p n).slow.Chart) (g' : ∀ n, (p' n).slow.Chart)
    (t : ∀ n, (p n).H=(p' n).H) (v : ∀ n, 0≤(p n).across 0*(p' n).across 0)
    (d : ∀ n, (p n).a=(p' n).a) :
    ∀ᶠ n in atTop, Phased.path (p n) (g n)=Phased.path (p' n) (g' n) := by
  obtain ⟨q,h,m⟩ := a.near_circle j
  obtain ⟨q',h',m'⟩ := a'.near_circle j'
  have e := Phased.same_sign h h' m m' v
  subst q'
  have r (n : ℕ) : (p n).slow.rate=(p' n).slow.rate := by
    rw [Profile.rate_eq,Profile.rate_eq,t]
  have w : Phased.Near (fun n => Phased.path (p n) (g n)) (Phased.circle q) :=
    fun δ b => (m δ b).mono fun n s x => s ((g n).time x)
  have w' : Phased.Near (fun n => Phased.path (p' n) (g' n)) (Phased.circle q) :=
    fun δ b => (m' δ b).mono fun n s x => s ((g' n).time x)
  exact Phased.single_unique a.rate_infinite h w w' (fun n => Phased.actual _ _)
    (fun n => by rw [r];exact Phased.actual _ _)
    (fun n => ((p n).single_iff (g n)).mpr (j n))
    (fun n => by rw [r];exact ((p' n).single_iff (g' n)).mpr (j' n))
    d (fun n => Phased.same_stress _ _ _ _)

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.same_single
