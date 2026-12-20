import SolitonClassification.Ray.BoxMiranda

/-! # A common zero subject to outward boundary exceptions -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem fixed_box {ι : Type} [Fintype ι] {a b : ι → ℝ} {F : (ι → ℝ) → ι → ℝ} (w : a≤b)
    (c : ContinuousOn F (Icc a b)) (m : MapsTo F (Icc a b) (Icc a b)) :
    ∃ x∈Icc a b, F x=x := by
  have l (x) (h : x∈Icc a b) (i) (k : x i=a i) : (x-F x) i≤0 :=
    sub_nonpos.mpr (k.trans_le ((m h).1 i))
  have u (x) (h : x∈Icc a b) (i) (k : x i=b i) : 0≤(x-F x) i :=
    sub_nonneg.mpr (((m h).2 i).trans_eq k.symm)
  obtain ⟨x,h,e⟩ := miranda w (continuousOn_id.sub c) l u
  exact ⟨x,h,(sub_eq_zero.mp e).symm⟩

theorem projected_zero {ι : Type} [Fintype ι] {a b : ι → ℝ} {F : (ι → ℝ) → ι → ℝ}
    (w : a≤b) (c : ContinuousOn F (Icc a b)) :
    ∃ x∈Icc a b, ∀ i, (x i=a i → F x i≤0) → (x i=b i → 0≤F x i) → F x i=0 := by
  let G (x : ι → ℝ) (i : ι) := max (a i) (min (b i) (x i-F x i))
  have k : ContinuousOn G (Icc a b) := by
    apply continuousOn_pi.mpr
    intro i
    unfold G
    fun_prop
  have m : MapsTo G (Icc a b) (Icc a b) :=
    fun _ _ => ⟨fun _ => le_max_left _ _,fun i => max_le (w i) (min_le_left _ _)⟩
  obtain ⟨x,h,e⟩ := fixed_box w k m
  refine ⟨x,h,fun i l u => ?_⟩
  have y := congrFun e i
  unfold G at y
  rcases le_total (x i-F x i) (b i) with p|p
  · rw [min_eq_right p] at y
    rcases le_total (a i) (x i-F x i) with q|q
    · rw [max_eq_right q] at y
      linarith
    · rw [max_eq_left q] at y
      linarith only [l y.symm,q,y]
  · rw [min_eq_left p,max_eq_right (w i)] at y
    linarith only [u y.symm,p,y]

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.projected_zero
