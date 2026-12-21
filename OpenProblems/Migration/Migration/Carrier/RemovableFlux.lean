import Migration.Carrier.WaveSquare

/-! # The singular boundary term is continuous and vanishes at a simple curvature zero -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {a b c s t : ℝ}

theorem pivot_at (h : k s = 0) (d : V.u s = c) : ContinuousAt (V.pivot c) s := by
  have a : p s ≠ 0 := by
    intro e
    have j := stress_law s
    rw [h,e] at j
    nlinarith [sq_pos_of_pos stress_pos]
  have v : Tendsto (fun t => (V.u t-c)/k t) (𝓝[≠] s) (𝓝 (V.w s/p s)) := by
    apply (((V.du s).tendsto_slope).div (k_d s).tendsto_slope a).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ s := hy
    rw [Pi.div_apply,slope_def_field,slope_def_field,d,h,sub_zero,div_div_div_cancel_right₀ (sub_ne_zero.mpr hy')]
  have r := ((p_cont.continuousAt (x := s)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {s}ᶜ))).mul (v.mul
      (((V.cu.continuousAt (x := s)).tendsto.sub_const c).mono_left nhdsWithin_le_nhds))
  rw [d,sub_self,mul_zero,mul_zero] at r
  rw [← continuousWithinAt_compl_self,ContinuousWithinAt,show V.pivot c s = 0 by
    simp [pivot,d]]
  apply r.congr
  intro t
  unfold pivot
  ring

theorem flux_cont (ha : k a = 0) (hb : k b = 0)
    (e : V.u a = c) (f : V.u b = c) (j : ∀ y ∈ Ioo a b, k y ≠ 0) :
    ContinuousOn (V.flux c) (Icc a b) := by
  intro y hy
  apply ContinuousAt.continuousWithinAt
  rcases hy.1.eq_or_lt with r|r
  · subst y
    exact (V.boundary_d c a).continuousAt.add (V.pivot_at ha e)
  rcases hy.2.eq_or_lt with v|v
  · subst y
    exact (V.boundary_d c b).continuousAt.add (V.pivot_at hb f)
  exact (V.flux_d c (j y ⟨r,v⟩)).continuousAt

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.pivot_at
#print axioms MigrationGeometry.Carrier.Jet.flux_cont
