import PenalizedMigration.ChargeClock
import PenalizedMigration.ChargeLabels
import Migration.RestartMaterialRelabel

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngleRecovery
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false

open Flow MaterialGauge
variable {h T lam : ℝ} {R c : ℝ → ℝ} {X : ℝ → ℝ → ℂ} {Z u : ℝ → ℝ → ℝ}

/-- The time variable is physical and the velocity is purely normal.
The parameter line is the universal covering of the fixed circle. -/
structure Physical (T lam : ℝ) (X : ℝ → ℝ → ℂ) : Prop where
  pos : 0<T
  cont : ContinuousOn (Function.uncurry X) (Icc 0 T ×ˢ (univ:Set ℝ))
  smooth : ContDiffOn ℝ ∞ (Function.uncurry X) (Icc 0 T ×ˢ (univ:Set ℝ))
  slices : ∀ t ∈ Icc 0 T, Function.Periodic (X t) period ∧
    ContDiff ℝ ∞ (X t) ∧ ∀ x, deriv (X t) x ≠ 0
  law : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => X s x)
    (-(force (X t) x - lam * curvature (X t) x) • normal (X t) x) t

/-- The clock and tangential component are still present here. -/
structure Normalized (h lam : ℝ) (R : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (X : ℝ → ℝ → ℂ) : Prop where
  pos : ∀ t, 0<R t
  cont : ContinuousOn (Function.uncurry X) (Icc 0 h ×ˢ (univ:Set ℝ))
  smooth : ContDiffOn ℝ ∞ (Function.uncurry X) (Ioo 0 h ×ˢ (univ:Set ℝ))
  slices : ∀ t ∈ Icc 0 h, Function.Periodic (X t) period ∧
    ContDiff ℝ ∞ (X t) ∧ ∀ x, deriv (X t) x ≠ 0
  horizontal : ∀ t ∈ Ioo 0 h, ∀ x, deriv (X t) x = R t • tangent (X t) x
  law : ∀ t ∈ Ioo 0 h, ∀ x, HasDerivAt (fun s => X s x)
    ((R t*u t x) • tangent (X t) x -
      (R t^4*(force (X t) x - lam * curvature (X t) x)) • normal (X t) x) t

def riding (X : ℝ → ℝ → ℂ) (Z : ℝ → ℝ → ℝ) (t : ℝ) := X t ∘ Z t

namespace Normalized
variable (p : Normalized h lam R u X) (z : Labels h Z u)
include p z

theorem transport {t : ℝ} (ht : t∈Ioo 0 h) (x : ℝ) :
    HasDerivAt (fun s => riding X Z s x)
      (-(R t^4*(force (riding X Z t) x - lam*curvature (riding X Z t) x)) •
        normal (riding X Z t) x) t := by
  let D : SmoothPeriodicImmersion (Ioo 0 h) :=
    ⟨isOpen_Ioo,period,period_pos,X,p.smooth,
      fun s hs => (p.slices s (Ioo_subset_Icc_self hs)).1,
      fun s hs => (p.slices s (Ioo_subset_Icc_self hs)).2.2⟩
  let Q : LabelMap D := ⟨period,period_pos,Z,z.joint,fun t _ => z.shift t,fun t _ => z.pos t⟩
  have T : tangent (riding X Z t) = tangent (X t) ∘ Z t := Q.tangent_eq ht
  have K : curvature (riding X Z t) = curvature (X t) ∘ Z t := Q.curvature_eq ht
  have F : force (riding X Z t) = force (X t) ∘ Z t := Q.force_eq ht
  have nb : Ioo 0 h ×ˢ (univ:Set ℝ) ∈ 𝓝 (t,Z t x) :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,mem_univ _⟩
  have d := (p.smooth.contDiffAt nb).differentiableAt (by simp)
  apply (along_rate (Y:=X) (l:=fun s => Z s x) d (p.law t ht (Z t x)) (z.path t ht x)).congr_deriv
  rw [F,K,p.horizontal t ht,neg_smul,smul_smul,mul_comm (u t (Z t x))]
  simp only [normal,T,Function.comp_apply,neg_smul]
  abel

theorem slice {t : ℝ} (ht : t∈Icc 0 h) :
    Function.Periodic (riding X Z t) period ∧ ContDiff ℝ ∞ (riding X Z t) ∧
      ∀ x,deriv (riding X Z t) x ≠ 0 := by
  obtain ⟨per,sm,reg⟩ := p.slices t ht
  refine ⟨fun x => ?_,sm.comp (z.space t),?_⟩
  · simp only [riding,Function.comp_apply,z.shift,per (Z t x)]
  · intro x
    have d := ((sm.differentiable (by simp) (Z t x)).hasDerivAt.scomp x
      ((z.space t).differentiable (by simp) x).hasDerivAt).deriv
    rw [riding,d]
    exact smul_ne_zero (z.pos t x).ne' (reg _)

theorem physical (q : ClockPath h T R c)
    (r : ContDiffOn ℝ ∞ R (Icc 0 h))
    (smooth : ContDiffOn ℝ ∞ (Function.uncurry X) (Icc 0 h ×ˢ (univ:Set ℝ))) :
    Physical T lam (fun t => riding X Z (c t)) := by
  have f : Continuous (fun v : ℝ × ℝ => (c v.1,v.2)) :=
    (q.cont.comp continuous_fst).prodMk continuous_snd
  have g : ContDiffOn ℝ ∞ (fun v : ℝ × ℝ => c v.1) (Icc 0 T ×ˢ (univ:Set ℝ)) :=
    (clock_closed q p.pos r).comp contDiffOn_fst (fun _ hv => hv.1)
  refine ⟨q.pos,?_,?_,fun t ht => p.slice z (q.into ht),?_⟩
  · exact p.cont.comp ((q.cont.comp continuous_fst).prodMk (z.cont.comp f)).continuousOn
      (fun _ hv => ⟨q.into hv.1,mem_univ _⟩)
  · exact smooth.comp (g.prodMk (z.edge.comp (g.prodMk contDiffOn_snd)
      (fun _ hv => ⟨q.into hv.1,mem_univ _⟩))) (fun _ hv => ⟨q.into hv.1,mem_univ _⟩)
  · intro t ht x
    apply ((p.transport z (q.inside ht) x).scomp t (q.speed t ht)).congr_deriv
    rw [smul_smul]
    congr 1
    field_simp [(p.pos (c t)).ne']

end Normalized

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.Normalized.transport
#print axioms MigrationGeometry.RestartDuhamel.Charge.Normalized.slice
#print axioms MigrationGeometry.RestartDuhamel.Charge.Normalized.physical
