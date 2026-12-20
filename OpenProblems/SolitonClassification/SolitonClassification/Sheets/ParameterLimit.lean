import SolitonClassification.Sheets.GeometricReturn

/-! # Recover the two limiting phase parameters of any bounded crossing -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace LocalArc

open Series

theorem Near.follow {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (h : Near F G univ)
    {u : ℕ → ℝ} {x : ℝ} (l : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => F n (u n)) atTop (𝓝 (G x)) :=
  (h x trivial).comp (tendsto_id.prodMk l)

theorem limit_hit {f g : ℕ → Track} {z : Frame} {r x y : ℝ} {u v : ℕ → ℝ}
    (h : Centered f z 0) (k : Centered g z (leadGap z r)) (i : 0<z.1.2)
    (l : Tendsto u atTop (𝓝 x)) (m : Tendsto v atTop (𝓝 y))
    (e : ∀ᶠ n in atTop, Hit (f n) (Series.reverse g n) (u n) (v n)) :
    Matches r x (-y-span) := by
  have w := k.backwards
  have a := tendsto_nhds_unique_of_eventuallyEq ((h.x.follow l).add (w.x.follow m))
    (tendsto_const_nhds (x:=(0:ℝ))) (e.mono fun _ j => j.1)
  have b := tendsto_nhds_unique_of_eventuallyEq (h.y.follow l) (w.y.follow m)
    (e.mono fun _ j => j.2)
  have p := (factor_pos i).ne'
  dsimp only [leadGap] at a b
  refine ⟨(opposite_wave y).1.trans (mul_left_cancel₀ p b.symm),?_⟩
  rw [travel_other]
  apply mul_left_cancel₀ p
  linarith

theorem limiting_pair {r x y : ℝ} (j : x∈Icc (-crest) crest)
    (q : r∈Ioo (0:ℝ) 1) (h : Matches r x (-y-span)) :
    x∈Ioo (-crest) crest ∧ label x=r ∧ y=x := by
  obtain ⟨a,b⟩ := (match_in_cell j q _).mp h
  exact ⟨(h.geometry j q).1,a,by linarith⟩

end LocalArc

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.limit_hit
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.limiting_pair
