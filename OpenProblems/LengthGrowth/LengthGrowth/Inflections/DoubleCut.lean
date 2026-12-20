import LengthGrowth.Inflections.ReturnCount

/-! # An asymmetric cutoff leaves the complete zero set in the unmodified core -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join


variable {a : Profile} {M L : ℝ} {u q K : ℝ → ℝ}

/-- Only agreement on the core and a uniform tail gap matter for the count. -/
structure SafeCut (a : Profile) (K : ℝ → ℝ) (M L : ℝ) : Prop where
  middle : ∀ x, |x| < 48 → K x = a.k x
  tail : ∀ x ∈ Icc (-M) L, 48 ≤ |x| → 1/2 ≤ |K x|

def joinedCut (a : Profile) (M L x : ℝ) :=
  if 0 ≤ x then truncated a L x else -truncated a M (-x)

theorem Clear.trunc_pos (h : Clear a) {x : ℝ} (i : 48 ≤ x) (L : ℝ) :
    1/2 ≤ truncated a L x := by
  unfold truncated
  nlinarith [h.tail x i,core_nonneg L x,core_le_one L x]

theorem Clear.safe_cut (h : Clear a) (ha : Matching.Front a)
    (m : 384 ≤ M) (l : 384 ≤ L) : SafeCut a (joinedCut a M L) M L := by
  constructor
  · intro x i
    unfold joinedCut
    obtain ⟨i,j⟩ := abs_lt.mp i
    split
    · rw [truncated,core_one (by linarith : 1 ≤ L) (by linarith : x ≤ L/8)]
      ring
    rw [truncated,core_one (by linarith : 1 ≤ M) (by linarith : -x ≤ M/8),(ha.parity x).1]
    ring
  intro x _ i
  unfold joinedCut
  split
  next e =>
    rw [abs_of_nonneg e] at i
    exact (h.trunc_pos i L).trans (le_abs_self _)
  next e =>
    rw [abs_of_neg (lt_of_not_ge e)] at i
    rw [abs_neg]
    exact (h.trunc_pos i M).trans (le_abs_self _)

theorem SafeCut.roots (h : SafeCut a K M L) (z : RobustThree a) (m : 48 ≤ M) (l : 48 ≤ L)
    (d : Differentiable ℝ u) (v : ∀ x ∈ Icc (-M) L, |u x| ≤ 1/100)
    (w : ∀ x ∈ Icc (-48:ℝ) 48, |deriv u x| ≤ 1/100) : ArcRoots (K+u) (-M) L := by
  have y (s) : HasDerivAt (a.k+u) ((a.p+deriv u) s) s := (a.dk s).add (d s).hasDerivAt
  obtain ⟨p,q⟩ := z m l _ _ y (by simpa using v) (by simpa using w)
  have g := p.arc y
  have r (x) (i : x ∈ Icc (-M) L) : (K+u) x = 0 ↔ (a.k+u) x = 0 := by
    rcases lt_or_ge |x| 48 with j|j
    · simp [h.middle x j]
    constructor
    · intro e
      have u' : K x = -u x := eq_neg_of_add_eq_zero_left e
      have k := h.tail x i j
      rw [u',abs_neg] at k
      linarith [v x i]
    exact fun e => ((q x i e).1.not_ge j).elim
  constructor
  · have t : {x ∈ Icc (-M) L | (K+u) x = 0} = {x ∈ Icc (-M) L | (a.k+u) x = 0} := by
      ext x
      exact and_congr_right (r x)
    rw [t,g.count]
  intro x i e
  have b := (r x i).mp e
  have a' : K+u =ᶠ[𝓝 x] a.k+u := by
    filter_upwards [(continuousAt_id.abs).eventually (gt_mem_nhds (q x i b).1)] with s j
    simp only [Pi.add_apply,h.middle s j]
  rw [a'.deriv_eq]
  exact g.regular x i b

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.Clear.safe_cut
#print axioms LengthGrowth.Inflections.SafeCut.roots
