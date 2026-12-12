import LengthGrowth.ActualFlow.RowsPrimitive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Recover the L² derivative of a canonical half-line representative.
This gives uniqueness of the derivative class without pointwise choices
of representatives in the Sobolev domain. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows

/-- Differentiate on a countable exhaustion by finite intervals. -/
theorem rep_deriv_ae (f g : H) : ∀ᵐ x ∂half, HasDerivAt (rep f g) (g x) x := by
  have hall : ∀ᵐ x : ℝ, ∀ n : ℕ, x ∈ uIcc (0:ℝ) (n:ℝ) →
      ∀ c ∈ uIcc (0:ℝ) (n:ℝ), HasDerivAt (fun y => ∫ r in c..y, g r) (g x) x := by
    apply ae_all_iff.mpr
    intro n
    have hi := (interval_L2 (Lp.memLp g) le_rfl (Nat.cast_nonneg (α := ℝ) n)).1
    exact hi.ae_hasDerivAt_integral
  apply (ae_restrict_iff' (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))).mpr
  filter_upwards [hall] with x hx hx0
  obtain ⟨n, hn⟩ := exists_nat_gt x
  have hmem : x ∈ uIcc (0:ℝ) (n:ℝ) := by
    rw [uIcc_of_le (Nat.cast_nonneg n)]
    exact ⟨le_of_lt hx0, hn.le⟩
  exact (hx n hmem 0 left_mem_uIcc).const_add (start f g)

/-- Continuity upgrades almost-everywhere equality on the open half-line
to pointwise equality up to the origin. -/
theorem rep_zero_of_ae (f g : H) (h : rep f g =ᵐ[half] 0) (x : ℝ) (hx : 0 ≤ x) :
    rep f g x = 0 := by
  have hpos : 0 < x + 1 := by linarith
  have he : rep f g =ᵐ[volume.restrict (Icc 0 (x + 1))] 0 := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact ae_mono (Measure.restrict_mono (fun _ ht => ht.1) le_rfl) h
  have hi := (interval_L2 (Lp.memLp g) le_rfl hpos.le).1
  have hp : ContinuousOn (prim g) (uIcc 0 (x + 1)) :=
    intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le hpos.le] at hp
  have hr : ContinuousOn (rep f g) (Icc 0 (x + 1)) := continuousOn_const.add hp
  exact Measure.eqOn_Icc_of_ae_eq volume hpos.ne he hr continuousOn_const ⟨hx, by linarith⟩

theorem derivative_unique (f g : H) (hf : f = 0) (h : rep f g =ᵐ[half] ⇑f) : g = 0 := by
  have hz : rep f g =ᵐ[half] 0 := h.trans (by rw [hf]; exact Lp.coeFn_zero ℂ 2 half)
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 half).symm
  filter_upwards [rep_deriv_ae f g, ae_restrict_mem (μ := volume) (show MeasurableSet (Ioi (0:ℝ)) from measurableSet_Ioi)] with x hd hx
  have hconst : HasDerivAt (rep f g) 0 x := by
    apply (hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (show 0 < x from hx)] with y hy
    exact rep_zero_of_ae f g hz y (le_of_lt hy)
  exact hd.unique hconst

#print axioms rep_deriv_ae
#print axioms rep_zero_of_ae
#print axioms derivative_unique

end LengthGrowth.RotatingFront.Rows
