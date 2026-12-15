import Migration.SlopeShift

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- No limit of the primitives moving the origin is needed. The circle
of possible relative translations is compact. -/
theorem shifted_ends {F : ℝ → ℝ → ℝ} {B : ℝ → ℝ} {l b : ℝ} (lb : l ≤ b)
    (cf : Continuous (Function.uncurry F)) (cb : ContinuousOn B (Icc l b))
    (pf : ∀ a ∈ Ioo l b, Function.Periodic (F a) period)
    (inward : ∀ x y, l < x → x ≤ y → y < b → Shifted (F y) (F x) (B y-B x)) :
    Shifted (F b) (F l) (B b-B l) := by
  rcases lb.eq_or_lt with e|lt
  · rw [e,sub_self]
    exact Shifted.refl _
  let L := IccExtend lb (fun v : Icc l b => B v)
  have cl : Continuous L := continuous_IccExtend_iff.mpr
    (continuousOn_iff_continuous_domRestrict.mp cb)
  have eq (v : ℝ) (hv : v ∈ Icc l b) : L v = B v := IccExtend_of_mem lb _ hv
  obtain ⟨m,lm,mb⟩ := exists_between lt
  let S := Ioo l m ×ˢ Ioo m b
  have mem : (l,b) ∈ closure S := by
    rw [show S = Ioo l m ×ˢ Ioo m b from rfl,closure_prod_eq,
      closure_Ioo lm.ne,closure_Ioo mb.ne]
    exact ⟨left_mem_Icc.mpr lm.le,right_mem_Icc.mpr mb.le⟩
  have sub : S ⊆ {z : ℝ × ℝ | ∃ θ ∈ Icc 0 period, ∀ x : ℝ,
      |F z.2 x - F z.1 (x+θ)| ≤ L z.2-L z.1} := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have ax : x ∈ Ioo l b := ⟨hx.1,hx.2.trans mb⟩
    have ay : y ∈ Ioo l b := ⟨lm.trans hy.1,hy.2⟩
    simp only [mem_ofPred_eq,eq x (Ioo_subset_Icc_self ax),eq y (Ioo_subset_Icc_self ay)]
    exact (inward x y hx.1 (hx.2.trans hy.1).le hy.2).phase (pf x ax)
  obtain ⟨θ,_,h⟩ := closure_minimal sub (closed_shift cf cl) mem
  simp only [eq l (left_mem_Icc.mpr lb),eq b (right_mem_Icc.mpr lb)] at h
  exact ⟨θ,h⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.shifted_ends
