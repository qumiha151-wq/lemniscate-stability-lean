import PenalizedMigration.ChargeNative
import Migration.VariationBootstrap

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngularReality AngleRecovery
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open AngleRecovery.Parametric

variable {h : ℝ} {m : ℝ → ℝ} {z : ℝ → State h}

def scalarPath (M : ℝ → ℝ → ℝ) : Family := fun u t => M u.1 t

theorem regularity (hh : 0<h)
    (s : ContDiff ℝ ∞ (fun u : Plane => shift u.2 (z u.1))) :
    Regular h (orbit (fun a => nativePhase hh (z a).1)) ∧
      Regular h (scalarPath (fun a => amount hh (z a))) := by
  constructor
  · refine ⟨_, (readPath_smooth h).comp s.fst, ?_⟩
    intro u t
    change readPath (shiftSpectrum u.2 (z u.1).1) t = nativePhase hh (z u.1).1 t u.2
    rw [readPath_apply,reconstructedAngle_shift,zero_add,nativePhase,
      projIcc_of_mem hh.le t.property]
  · have p : ContDiff ℝ ∞ (fun u : Plane => meanSpec (shiftSpectrum u.2 (z u.1).2)) :=
      (multiplier_smooth h keep keep_small).comp s.snd
    refine ⟨_, (readPath_smooth h).comp p, ?_⟩
    intro u t
    change readPath (meanSpec (shiftSpectrum u.2 (z u.1).2)) t = amount hh (z u.1) t
    rw [mean_read,shiftSpectrum_apply,amount,projIcc_of_mem hh.le t.property]
    simp [Field.wave]

theorem angle_smooth (hh : 0<h)
    (r : Regular h (orbit (fun a => nativePhase hh (z a).1))) (a t : ℝ) :
    ContDiff ℝ ∞ (nativePhase hh (z a).1 t) := by
  let u := projIcc 0 h hh.le t
  have s : ContDiff ℝ ∞ (nativePhase hh (z a).1 u) :=
    (r.slice_smooth u.property).comp (contDiff_const.prodMk contDiff_id)
  unfold nativePhase at s ⊢
  rw [projIcc_of_mem hh.le u.property] at s
  exact s

theorem angle_periodic (hh : 0<h) (x : Spectrum h) (t : ℝ) :
    Function.Periodic (nativePhase hh x t) period := by
  let u := projIcc 0 h hh.le t
  have p := Field.field_periodic (Field.angleSpectrum x) u
  rw [show Field.field (Field.angleSpectrum x) u = reconstructedAngle x u
    from funext (Field.angle_field x u)] at p
  exact fun s => congrArg Complex.re (p s)

theorem data_symm (f : ℝ → ℝ) (pf : Function.Periodic f period) (sf : ContDiff ℝ ∞ f) :
    reflectData (realData f pf sf) = realData f pf sf := by
  apply Subtype.ext
  funext n
  change conj (realData f pf sf (-n)) = realData f pf sf n
  simp only [realData_apply,Complex.real_smul,map_mul,Complex.conj_ofReal,Int.cast_neg,neg_sq]
  rw [coeff_integral,coeff_integral,Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal,
    ←intervalIntegral.intervalIntegral_conj]
  congr 2
  apply intervalIntegral.integral_congr
  intro s _
  simp only [character,neg_neg,fourier_neg,map_mul,Complex.conj_ofReal]

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.regularity
#print axioms MigrationGeometry.RestartDuhamel.Charge.angle_smooth
#print axioms MigrationGeometry.RestartDuhamel.Charge.angle_periodic
#print axioms MigrationGeometry.RestartDuhamel.Charge.data_symm
