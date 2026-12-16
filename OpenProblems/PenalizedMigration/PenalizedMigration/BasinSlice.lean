import PenalizedMigration.BasinBalance
import PenalizedMigration.BasinTrace

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [TopologicalSpace X]
  {a : X → ℝ → ℝ} {m : X → ℝ}

theorem avg_cont (q : Continuous (Function.uncurry a)) :
    Continuous (fun x => AngleRecovery.average (a x)) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) q 0 period).div_const period

theorem prim_cont (q : Continuous (Function.uncurry a)) :
    Continuous (fun p : X × ℝ =>
      ∫ y in (0:ℝ)..p.2, a p.1 y - AngleRecovery.average (a p.1)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun p y => a p.1 y - AngleRecovery.average (a p.1)) _ continuous_snd
  exact (q.comp (continuous_fst.fst.prodMk continuous_snd)).sub
    ((avg_cont q).comp continuous_fst.fst)

structure Slice (a : X → ℝ → ℝ) : Prop where
  angle : Continuous (Function.uncurry a)
  first : Continuous (fun p : X × ℝ => iteratedDeriv 1 (a p.1) p.2)
  second : Continuous (fun p : X × ℝ => iteratedDeriv 2 (a p.1) p.2)

theorem native_slice {h : ℝ} (hh : 0<h) {z : X → Spectrum h} {t : X → ℝ}
    (cz : Continuous z) (ct : Continuous t) :
    Slice (fun x => nativePhase hh (z x) (t x)) :=
  ⟨native_cont hh (cz.comp continuous_fst) (ct.comp continuous_fst) continuous_snd,
    v_cont hh (cz.comp continuous_fst) (ct.comp continuous_fst) continuous_snd,
    w_cont hh (cz.comp continuous_fst) (ct.comp continuous_fst) continuous_snd⟩

namespace Slice
variable (p : Slice a)
include p

theorem frame : Continuous (fun x : X × ℝ => direction (a x.1 x.2)) :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp p.angle).mul continuous_const)

theorem sq : Continuous (Function.uncurry (fun x => squareRate (a x))) := p.first.pow 2

theorem density : Continuous (Function.uncurry (fun x => stress (a x))) :=
  (p.second.pow 2).sub ((p.first.pow 4).div_const 2)

theorem mean (q : Continuous m) : Continuous (fun x => drift (a x) (m x)) :=
  (avg_cont p.density).add (q.mul (avg_cont p.sq))

theorem recoil (q : Continuous m) :
    Continuous (Function.uncurry (fun x => bulk (a x) (m x))) := by
  have cs : Continuous (Function.uncurry (fun x => integralStress (a x))) :=
    prim_cont p.density
  have cm : Continuous (Function.uncurry (fun x => cumulative (a x))) := prim_cont p.sq
  have e := (cs.sub ((avg_cont cs).comp continuous_fst)).add
    ((q.comp continuous_fst).mul (cm.sub ((avg_cont cm).comp continuous_fst)))
  exact ((Complex.continuous_ofReal.comp e).mul p.frame).add
    ((Complex.continuous_ofReal.comp ((p.first.pow 3).div_const 2)).mul
      (continuous_const.mul p.frame))

end Slice

theorem bulk_cont {f : ℝ → ℝ} (sf : ContDiff ℝ ∞ f) (u : ℝ) : Continuous (bulk f u) := by
  have a : Slice (fun _ : ℝ => f) :=
    ⟨sf.continuous.comp continuous_snd,
      (sf.continuous_iteratedDeriv 1 (by decide)).comp continuous_snd,
      (sf.continuous_iteratedDeriv 2 (by decide)).comp continuous_snd⟩
  exact (a.recoil (continuous_const (y:=u))).comp
    ((continuous_const (y:=(0:ℝ))).prodMk continuous_id)

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Slice.recoil
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Slice.mean
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.bulk_cont
