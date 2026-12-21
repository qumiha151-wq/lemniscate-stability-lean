import PenalizedMigration.Carrier.FixedLabels

/-! # Time-independent reparametrization preserves the purely normal physical equation -/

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
open Gap MaterialGauge
variable {J : Set ℝ} {D : Flow.SmoothPeriodicImmersion J} {a b t T γ : ℝ}
    {q : ℝ → ℝ} {F : ℝ → ℝ → ℂ}

def Relabel.map (d : Relabel q) (D : Flow.SmoothPeriodicImmersion J) (e : D.period = period) :
    LabelMap D where
  period := period
  period_pos := PhysicalModes.period_pos
  q := fun _ => q
  smooth := (d.smooth.comp contDiff_snd).contDiffOn
  degreeOne := by intro t _ x; rw [e,d.shift]
  positive := fun _ _ => d.pos

theorem Relabel.physical (d : Relabel q) (k : Physical T γ F) :
    Physical T γ (fun t => F t ∘ q) := by
  have s : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (z.1,q z.2)) :=
    contDiff_fst.prodMk (d.smooth.comp contDiff_snd)
  have h : ContDiffOn ℝ ∞ (Function.uncurry (fun t => F t ∘ q)) (strip T) :=
    k.smooth.comp s.contDiffOn (fun _ i => ⟨i.1,mem_univ _⟩)
  refine ⟨k.pos,h.continuousOn,h,?_,?_⟩
  · intro t ht
    obtain ⟨u,l,v⟩ := k.slices _ ht
    refine ⟨fun x => by rw [Function.comp_apply,d.shift,u]; rfl,l.comp d.smooth,fun x => ?_⟩
    rw [(((l.differentiable (by simp) _).hasDerivAt).scomp x
      (d.smooth.differentiable (by simp) x).hasDerivAt).deriv]
    exact smul_ne_zero (d.pos _).ne' (v _)
  intro t ht x
  let Q := d.map (Penalty.physical_iff.mp k).interior rfl
  have z : Flow.tangent (F t ∘ q) = Flow.tangent (F t) ∘ q := Q.tangent_eq ht
  have v : Flow.curvature (F t ∘ q) = Flow.curvature (F t) ∘ q := Q.curvature_eq ht
  have l : Flow.force (F t ∘ q) = Flow.force (F t) ∘ q := Q.force_eq ht
  apply (k.law t ht (q x)).congr_deriv
  rw [l,v,Flow.normal,Flow.normal,z]
  rfl

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Relabel.physical
