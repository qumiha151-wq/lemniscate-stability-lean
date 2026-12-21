import PenalizedMigration.Carrier.CompactFibres
import Migration.Carrier.FreeFromSlices

/-! # Uniform closeness on the entire overlap, at matching physical times -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 425000
variable {h : ℝ} {hh : 0 < h}
open Parametric GeometricRate
variable {m : ℝ} {θ : ℝ → ℝ → ℝ} {A : ℝ → ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ}

namespace Family
variable (p : Family h m θ A M)
include p

theorem matching (b : ℂ) {r : ℝ} (v : 0 < r) {ε : ℝ} (d : 0 < ε) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ t ∈ Icc 0 h, ∀ u ∈ Icc 0 h, ∀ x ∈ cell,
      elapsed (scaleR r (A a) (M a)) t = elapsed (scaleR r (A 0) (M 0)) u →
      dist (Charge.plane b r (A a) (M a) t x) (Charge.plane b r (A 0) (M 0) u x) < ε := by
  let K := Icc (0:ℝ) h × Icc (0:ℝ) h × cell
  let _ : CompactSpace cell := by unfold cell; infer_instance
  have T : Continuous (fun z : ℝ × K => z.2.1) := continuous_fst.comp continuous_snd
  have U : Continuous (fun z : ℝ × K => z.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have X : Continuous (fun z : ℝ × K => z.2.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have q := p.elapsed_joint r
  have w := (p.plane 0 b r).continuous
  have f := q.comp (continuous_fst.prodMk T)
  have g := q.comp ((continuous_const (y:=0)).prodMk U)
  have l := w.comp ((continuous_fst.prodMk X).prodMk T)
  have j := w.comp (((continuous_const (y:=0)).prodMk X).prodMk U)
  have e := compact_comparison f g l j (by
    rintro ⟨t,u,x⟩ a
    have z := (p.elapsed_increasing v 0).injOn t.property u.property a
    have k : t = u := Subtype.ext z
    cases k
    rfl) d
  filter_upwards [e] with a k
  exact fun t i u y x s => k (⟨t,i⟩,⟨u,y⟩,⟨x,s⟩)

end Family

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Family.matching
