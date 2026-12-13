import Migration.VariationBootstrap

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

abbrev ComplexFamily := Plane → ℝ → ℂ

structure PlaneJets (H : ℝ) (n : ℕ) (X : ComplexFamily) : Prop where
  re : Jets H n (fun z t => (X z t).re)
  im : Jets H n (fun z t => (X z t).im)

variable {H : ℝ} {n : ℕ} {X Y : ComplexFamily} {F : Family}

theorem PlaneJets.add (p : PlaneJets H n X) (q : PlaneJets H n Y) :
    PlaneJets H n (fun z t => X z t+Y z t) :=
  ⟨p.re.add q.re,p.im.add q.im⟩

theorem PlaneJets.smul (p : PlaneJets H n X) (q : Jets H n F) :
    PlaneJets H n (fun z t => F z t • X z t) :=
  by
    constructor
    · simpa only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] using q.mul p.re
    · simpa only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero] using q.mul p.im

theorem PlaneJets.scale (p : PlaneJets H n X) (q : Jets H n F) :
    PlaneJets H n (fun z t => (F z t:ℂ)*X z t) := by
  simpa only [Complex.real_smul] using p.smul q

theorem PlaneJets.turn (p : PlaneJets H n X) :
    PlaneJets H n (fun z t => Complex.I*X z t) := by
  constructor
  · simpa only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub] using p.im.neg
  · simpa only [Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add] using p.re

theorem PlaneJets.continuous (p : PlaneJets H n X) :
    Continuous (fun z : Plane × Icc (0:ℝ) H => X z.1 z.2) := by
  have a := Complex.continuous_ofReal.comp p.re.regular.continuous_joint
  have b := Complex.continuous_ofReal.comp p.im.regular.continuous_joint
  exact (a.add (b.mul (continuous_const (y:=Complex.I)))).congr
    (fun z => Complex.re_add_im _)

theorem PlaneJets.space (p : PlaneJets H n X) :
    PlaneJets H n (fun z t => ∫ x in (0:ℝ)..z.2, X (z.1,x) t) := by
  have it (z : Plane) (t : ℝ) (ht : t∈Icc 0 H) :
      IntervalIntegrable (fun x => X (z.1,x) t) volume 0 z.2 := by
    have c : Continuous (fun x => X (z.1,x) t) :=
      p.continuous.comp ((continuous_const.prodMk continuous_id).prodMk
        (continuous_const (y:=(⟨t,ht⟩ : Icc (0:ℝ) H))))
    exact c.intervalIntegrable ..
  exact ⟨p.re.primitiveX.congr (fun z t ht => (Complex.reCLM.intervalIntegral_comp_comm (it z t ht)).symm),
    p.im.primitiveX.congr (fun z t ht => (Complex.imCLM.intervalIntegral_comp_comm (it z t ht)).symm)⟩

theorem plane_joint (p : ∀ n, PlaneJets H n X) :
    ContDiffOn ℝ ∞ (Function.uncurry X) ((univ : Set Plane) ×ˢ Ioo 0 H) := by
  have a := Complex.ofRealCLM.contDiff.comp_contDiffOn (joint_smooth (fun n => (p n).re))
  have b := Complex.ofRealCLM.contDiff.comp_contDiffOn (joint_smooth (fun n => (p n).im))
  exact (a.add (b.mul (contDiffOn_const (c:=Complex.I)))).congr
    fun _ _ => (Complex.re_add_im _).symm

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.PlaneJets.space
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.plane_joint
