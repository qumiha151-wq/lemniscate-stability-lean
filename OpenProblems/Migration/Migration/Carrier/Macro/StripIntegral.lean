import Migration.Carrier.Macro.MovingWeight

/-! # Integrate a local differential inequality over an arbitrary spatial period -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

variable {a b t k : ℝ}


variable {F G : ℝ → ℝ → ℝ} {x y : ℝ}

theorem strip_section (p : Continuous (Function.uncurry F)) (t : ℝ) :
    Continuous (F t) := p.comp (continuous_const.prodMk continuous_id)

theorem strip_d (p : Continuous (Function.uncurry F))
    (q : Continuous (Function.uncurry G))
    (h : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun z => F z x) (G t x) t)
    (u : x ≤ y) (v : t ∈ Ioo a b) :
    HasDerivAt (fun z => ∫ r in x..y, F z r) (∫ r in x..y, G t r) t := by
  obtain ⟨C,w⟩ := ((isCompact_Icc (a:=a) (b:=b)).prod
    (isCompact_Icc (a:=x) (b:=y))).exists_bound_of_continuousOn q.continuousOn
  simp only [intervalIntegral.integral_of_le u]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G)
    (bound:=fun _ => C) (Ioo_mem_nhds v.1 v.2)
    (Eventually.of_forall fun s => (strip_section p s).aestronglyMeasurable)
    (strip_section p t).integrableOn_Ioc (strip_section q t).aestronglyMeasurable
    ?_ continuous_const.integrableOn_Ioc ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r r0 s s0
    exact w (s,r) ⟨Ioo_subset_Icc_self s0,Ioc_subset_Icc_self r0⟩
  exact Eventually.of_forall fun r s s0 => h s s0 r

theorem integrate_flux {E D V W P : ℝ → ℝ} {r : ℝ}
    (u : x ≤ y) (e : Continuous E) (d : Continuous D) (v : Continuous V)
    (p : Continuous P) (w : ∀ s, HasDerivAt W (V s) s) (h : W y = W x)
    (l : ∀ s, P s ≤ D s + 2*r*E s + V s) :
    (∫ s in x..y, P s) ≤ (∫ s in x..y, D s) + 2*r*(∫ s in x..y, E s) := by
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => w s)
    (v.intervalIntegrable x y)
  rw [h,sub_self] at i
  have c : Continuous (fun z => 2*r*E z) := continuous_const.mul e
  have j : Continuous (fun z => D z + 2*r*E z) := d.add c
  have f := intervalIntegral.integral_mono_on (μ:=volume) u (p.intervalIntegrable _ _)
    (((d.add c).add v).intervalIntegrable _ _) (fun s _ => l s)
  simp only [Pi.add_apply] at f
  rw [intervalIntegral.integral_add (j.intervalIntegrable ..)
    (v.intervalIntegrable ..),i,add_zero,intervalIntegral.integral_add
    (d.intervalIntegrable ..) (c.intervalIntegrable ..),intervalIntegral.integral_const_mul] at f
  exact f

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.strip_d
#print axioms MigrationGeometry.Carrier.Macro.integrate_flux
