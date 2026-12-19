import SolitonClassification.Limits.HalfRevolution

/-! # Recover the axis ratio even when the support period is very short -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 92000

namespace ClosedSimilarity.Limits

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem support_min {u : ℕ → ℝ} {L : ℝ} (l : Tendsto u atTop (𝓝 L))
    (h : ∀ n, (p n).SupportLap (u n)) :
    ∃ x∈Icc 0 L, ∀ y, ‖W x‖≤‖W y‖ := by
  choose t _i k g using fun n => (p n).least_stress
  choose s i j using fun n => ((p n).w_period (h n)).exists_mem_Ico (h n).positive (t n) 0
  simp only [zero_add] at i
  obtain ⟨x,m,φ,o,v⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=L+1)).tendsto_subseq' (x:=s)
    ((l.eventually_lt_const (by linarith : L<L+1)).mono fun n a =>
      ⟨(i n).1,((i n).2.trans a).le⟩).frequently
  refine ⟨x,⟨m.1,le_of_tendsto_of_tendsto v (l.comp o.tendsto_atTop)
    (Eventually.of_forall fun n => (i (φ n)).2.le)⟩,fun y => ?_⟩
  exact le_of_tendsto_of_tendsto ((a.norm x).comp (o.tendsto_atTop.prodMk v))
    (((a.value y).norm).comp o.tendsto_atTop) (Eventually.of_forall fun n =>
      ((j (φ n)).symm.trans (k _)).trans_le (g (φ n) y))

theorem support_class {u : ℕ → ℝ} {L : ℝ} (e : Ellipse Y W)
    (l : Tendsto u atTop (𝓝 L)) (h : ∀ n, (p n).SupportLap (u n)) :
    ratio Y=1 ∨ ∃ q : ℕ, 1≤q ∧ angleFrom W 0 L=q*π := by
  have m := ge_of_tendsto l (Eventually.of_forall fun n => (h n).positive.le)
  rcases m.eq_or_lt with rfl|i
  · left
    obtain ⟨x,j,k⟩ := a.support_min l h
    rw [Icc_self,mem_singleton_iff] at j
    obtain ⟨y,r⟩ := e.min_weight
    have t := k y
    rw [j,(Profile.trace a).peak,r] at t
    nlinarith [e.ratio_bounds.1,e.ratio_bounds.2]
  apply e.half_revolution i
  simpa only [zero_add,(Profile.trace a).peak] using
    a.scalar_period l (fun n => (p n).w_period (h n)) 0

theorem minimum_support_limit (e : Ellipse Y W) {L : ℝ}
    {u : ℕ → ℝ} (l : Tendsto u atTop (𝓝 L))
    (h : ∀ n, (p n).SupportLap (u n)) :
    Tendsto (fun n => (p n).minimumStress) atTop (𝓝 (ratio Y^2)) := by
  choose t _i w k using fun n => (p n).least_stress
  choose x i r using fun n => ((p n).w_period (h n)).exists_mem_Ico (h n).positive (t n) 0
  simp only [zero_add] at i
  have j (n : ℕ) := (r n).symm.trans (w n)
  apply tendsto_order.mpr
  constructor
  · intro b u
    by_contra m
    obtain ⟨φ,h,v⟩ := extraction_of_frequently_atTop
      ((not_eventually.mp m).and_eventually
        (l.eventually_lt_const (by linarith : L<L+1)))
    have g (n : ℕ) : x (φ n)∈Icc 0 (L+1) := ⟨(i _).1,((i _).2.trans (v n).2).le⟩
    obtain ⟨t,_,ψ,r,y⟩ := isCompact_Icc.tendsto_subseq g
    have q := (a.norm t).comp ((h.tendsto_atTop.comp r.tendsto_atTop).prodMk y)
    have f : ‖W t‖≤b := le_of_tendsto q (Eventually.of_forall fun n =>
      (j _).trans_le (le_of_not_gt (v (ψ n)).1))
    exact u.not_ge ((e.lower_weight t).trans f)
  intro b u
  obtain ⟨t,v⟩ := e.min_weight
  have f := (a.value t).norm.eventually_lt_const (v.trans_lt u)
  exact f.mono fun n m => (k n _).trans_lt m

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.support_class
#print axioms ClosedSimilarity.Limits.Convergence.minimum_support_limit
