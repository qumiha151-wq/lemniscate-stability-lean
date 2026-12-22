import Migration.Carrier.Evolution.KernelDecay

/-! # Joint regularity and differential equation before taking spatial coefficients -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d : ℝ} {c : ℝ × ℝ → ℝ} {s t r x : ℝ} {σ ν : ℝ}

abbrev Triangle := (ℝ × ℝ) × ℝ

theorem Rate.regular (h : Rate c A B d) (σ ν : ℝ) :
    ContDiff ℝ ∞ (fun z : Triangle => propagator c σ ν z.1.1 z.1.2 z.2) := by
  have b : ContDiff ℝ ∞ (fun z : Triangle => along c (σ*z.1.2) (σ*z.1.1) z.2) :=
    h.smooth_along.comp
      ((contDiff_const (c := (0:ℝ)) |>.prodMk ((contDiff_const.mul contDiff_fst.snd).prodMk
        (contDiff_const.mul contDiff_fst.fst))).prodMk contDiff_snd)
  simp only [propagator,scaled_along]
  exact Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul ((contDiff_fst.fst.sub contDiff_fst.snd).mul b)).exp

theorem Rate.regular_weight (h : Rate c A B d) (σ ν : ℝ) :
    ContDiff ℝ ∞ (fun z : Triangle => weighted c σ ν z.1.1 z.1.2 z.2) :=
  (Complex.ofRealCLM.contDiff.comp
    (h.smooth.comp₂ (contDiff_const.mul contDiff_fst.fst) contDiff_snd)).mul (h.regular σ ν)

theorem Rate.kernel_deriv (h : Rate c A B d) (σ ν t s x : ℝ) :
    HasDerivAt (fun u => propagator c σ ν u s x) (-(ν:ℂ)*weighted c σ ν t s x) t := by
  have a : Continuous (fun u => c (σ*u,x)) :=
    h.smooth.continuous.comp ((continuous_const.mul continuous_id).prodMk continuous_const)
  have b := intervalIntegral.integral_hasDerivAt_right (a.intervalIntegrable s t)
    (a.stronglyMeasurableAtFilter ..) a.continuousAt
  apply ((b.const_mul (-ν)).exp.ofReal_comp).congr_deriv
  unfold weighted propagator
  push_cast
  ring

theorem Rate.periodic (h : Rate c A B d) (σ ν t s : ℝ) :
    Cyclic (propagator c σ ν t s) := by
  intro x
  simp only [propagator,h.period]

theorem Rate.periodic_weight (h : Rate c A B d) (σ ν t s : ℝ) :
    Cyclic (weighted c σ ν t s) := by
  intro x
  simp only [weighted,propagator,h.period]

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.regular
#print axioms MigrationGeometry.Carrier.Evolution.Rate.regular_weight
#print axioms MigrationGeometry.Carrier.Evolution.Rate.kernel_deriv
