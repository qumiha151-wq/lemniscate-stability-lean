import PenalizedMigration.ChargeTimeBoundary
import PenalizedMigration.ChargeFieldRate
import PenalizedMigration.ChargeFlux

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngleRecovery
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false

open Parametric GeometricRate

variable {h : ℝ} {n : ℕ} {θ : ℝ → ℝ → ℝ}
  {A : ℝ → ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ}

open LengthGrowth.RotatingFront.Rows.Join

private theorem centered {g : ℝ → ℝ} (cg : Continuous g) (pg : Function.Periodic g period) :
    Function.Periodic (fun x => ∫ u in (0:ℝ)..x, g u - AngleRecovery.average g) period := by
  have pp : Function.Periodic (fun u => g u - AngleRecovery.average g) period := fun u => by simp only [pg u]
  have z : (∫ u in (0:ℝ)..period,g u - AngleRecovery.average g) = 0 := by
    rw [intervalIntegral.integral_sub (cg.intervalIntegrable ..)
      intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul,AngleRecovery.average]
    field_simp [period_pos.ne']
    ring
  intro x
  dsimp only
  rw [pp.intervalIntegral_add_eq_add 0 x
    (fun s u => (cg.sub continuous_const).intervalIntegrable s u),zero_add,z,add_zero]

theorem drift_periodic {f : ℝ → ℝ} (s : ContDiff ℝ ∞ f) (pf : Function.Periodic f period)
    (m : ℝ) : Function.Periodic (tangential f m) period := by
  have sm : ContDiff ℝ 4 f := s.of_le (by decide)
  have v := periodic_jet pf 1
  have w := periodic_jet pf 2
  have a : Function.Periodic (integralStress f) period :=
    centered (continuous_stress sm) (fun x => by rw [stress,stress,v x,w x])
  have b : Function.Periodic (cumulative f) period :=
    centered (square_cont sm) (fun x => by rw [squareRate,squareRate,v x])
  intro x
  simp only [tangential,tangentRate,slide,a x,b x,v x,w x]

structure Labels (h : ℝ) (Z : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous (Function.uncurry Z)
  joint : ContDiffOn ℝ ∞ (Function.uncurry Z) (Ioo 0 h ×ˢ (univ:Set ℝ))
  edge : ContDiffOn ℝ ∞ (Function.uncurry Z) (Icc 0 h ×ˢ (univ:Set ℝ))
  start : ∀ x, Z 0 x = x
  space : ∀ t, ContDiff ℝ ∞ (Z t)
  pos : ∀ t x, 0<deriv (Z t) x
  shift : ∀ t x, Z t (x+period) = Z t x + period
  onto : ∀ t, Function.Surjective (Z t)
  path : ∀ t ∈ Ioo 0 h, ∀ x, HasDerivAt (fun s => Z s x) (-u t (Z t x)) t

theorem solve_labels (hh : 0<h) (u : ℝ → ℝ → ℝ)
    (q : ∀ j, Jets h j (omitFirst u)) (per : ∀ t, Function.Periodic (u t) period) :
    ∃ Z, Labels h Z u := by
  let V := fun z : Plane => fun t => -u t z.2
  have jets : ∀ j, Jets h j V := fun j => (q j).neg
  have space := clip_space hh.le (jets 0).regular
  have pv (t : ℝ) : Function.Periodic (clip hh.le V t) period := by
    intro x
    exact congrArg Neg.neg (per _ x)
  have d := odeData_of_periodic (space 1) period_pos pv
  obtain ⟨Z,z⟩ := d.solve
  refine ⟨Z,z.cont,smooth_labels hh.le jets z,labels_closed hh jets z,
    z.start,z.smooth space,?_,z.shift d pv,
    fun t => (z.bijective (space 1) period_pos pv t).surjective,?_⟩
  · obtain ⟨W,a,b⟩ := (space 1).step
    exact z.jacobian_pos b.base a
  · intro t ht x
    simpa only [V,clip,projIcc_of_mem hh.le (Ioo_subset_Icc_self ht)] using z.rate t x

theorem coordinates (p : Deformation h θ A M) (hh : 0<h) (a : ℝ) :
    ∃ Z, Labels h Z (fun t => tangential (A a t) (M a t)) := by
  refine solve_labels hh _ ?_ (fun t => drift_periodic (p.smooth a t) (p.periodic a t) _)
  intro j
  obtain ⟨s,m⟩ := p.jets j
  exact (((s.primitive_stress.sub s.primitive_stress.meanXParam).sub
    ((s.jetX 1).mul (s.jetX 2))).add (m.mul (shift_jets s))).relabel
      (g:=fun z => (a,z.2)) (contDiff_const.prodMk contDiff_snd)

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.drift_periodic
#print axioms MigrationGeometry.RestartDuhamel.Charge.solve_labels
#print axioms MigrationGeometry.RestartDuhamel.Charge.coordinates
