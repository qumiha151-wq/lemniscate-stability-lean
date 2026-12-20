import SolitonClassification.Counting.VisitAngle

/-! # Two-sided estimates for every hit in a physical return strip. -/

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

namespace Counting
open Series

variable {N M k r : ℕ} {K : ℕ → ℝ}

def band (K x : ℝ) := K⁻¹ ≤ x ∧ x ≤ K

theorem in_band {x : ℕ → ℝ} {L : ℝ} (v : Tendsto K atTop atTop) (p : 0<L)
    (h : Tendsto x atTop (𝓝 L)) : ∀ᶠ n in atTop, band (K n) (x n) := by
  filter_upwards [v.inv_tendsto_atTop.eventually_le_const (show 0<L/2 by linarith),
    h.eventually (lt_mem_nhds (half_lt_self p)),h.eventually_le_const (show L<L+1 by linarith),
    v.eventually (eventually_ge_atTop (L+1))] with n a b c d
  exact ⟨a.trans (le_of_lt b),c.trans d⟩

def rowSine {p : Profile} (g : p.slow.Chart) (d : ℝ) (N M k : ℕ) (x y : ℝ) :=
  sineAt p (arclength g (arcTime p (arcTime p d span) x))
    (arclength g (arcTime p (secondStart (p:=p) d N M k) (-y)))

def AngleBand {p : Profile} (g : p.slow.Chart) (d : ℝ) (N M k : ℕ) (K : ℝ) :=
  ∀ x y, RowHit g d N M k x y →
    band K (multiplier N (residue N M k) p.H*rowSine g d N M k x y)

theorem Visit.band (w : Visit N k r) (i : 0<k) (v : Tendsto K atTop atTop) :
    ∀ᶠ n in atTop, AngleBand (w.s.g n) (w.launch n) N (w.M n) k (K n) := by
  unfold AngleBand
  apply w.reduce_hits
  intro φ f x y u z h _ _ _
  obtain ⟨_,p,q⟩ := (w.sub f).angle (x:=x) (y:=y) i (Eventually.of_forall h)
  filter_upwards [in_band (v.comp f.tendsto_atTop) p q] with n e
  rw [w.residue_eq]
  exact e

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Visit.band
