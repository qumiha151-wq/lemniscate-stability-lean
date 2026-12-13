import Migration.VariationPartial
import Migration.VariationRegular

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

variable {H : ℝ} {n : ℕ} {F G : Family}

theorem Jets.congr (p : Jets H n F) (eq : ∀ z, ∀ t ∈ Icc 0 H, G z t = F z t) :
    Jets H n G := by
  have g : Regular H G := by
    obtain ⟨W,sm,rep⟩ := p.regular
    exact ⟨W,sm,fun z t => (rep z t).trans (eq z t t.property).symm⟩
  cases n with
  | zero => exact g
  | succ n =>
    obtain ⟨_,D,r,d⟩ := p
    refine ⟨g,D,?_,d⟩
    intro z t ht
    apply (r z t ht).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact eq z x (Ioo_subset_Icc_self hx)

def jetX (j : ℕ) (F : Family) : Family :=
  fun z t => iteratedDeriv j (fun x => F (z.1,x) t) z.2

/-- Spatial derivatives preserve the number of available time derivatives. -/
theorem Jets.jetX (p : Jets H n F) (j : ℕ) : Jets H n (jetX j F) := by
  induction j with
  | zero =>
    apply p.congr
    intro z _ _
    simp only [Parametric.jetX,iteratedDeriv_zero]
  | succ j ih =>
    apply (ih.partialAlong (0,1)).congr
    rintro ⟨s,x⟩ t ht
    have a := (ih.regular.slice_smooth ht).differentiable (by simp) (s,x)
    have d := (a.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x s).prodMk (hasDerivAt_id' x))).deriv
    unfold Parametric.jetX
    rw [iteratedDeriv_succ]
    exact d

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Jets.jetX
