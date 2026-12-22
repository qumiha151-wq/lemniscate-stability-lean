import Migration.Carrier.Evolution.FourierParameter
import Migration.Carrier.Frequency.SeriesCoefficients

/-! # Every Fourier coefficient of the propagator satisfies the time identity with exact diagonal trace -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d : ℝ} {c : ℝ × ℝ → ℝ} {s t r x : ℝ} {σ ν : ℝ}

theorem K_diagonal (c : ℝ × ℝ → ℝ) (σ ν : ℝ) (n : ℤ) (t : ℝ) :
    K c σ ν n t t = (Pi.single 0 1 : ℤ → ℂ) n := by
  rw [K,← cf_mode 0 0]
  congr 2
  funext x
  simp [propagator,Frequency.mode,tone]

namespace Rate
variable (h : Rate c A B d)
include h

theorem K_cont (σ ν : ℝ) (n : ℤ) : Continuous (Function.uncurry (K c σ ν n)) :=
  cf_continuous (h.regular σ ν).continuous n

theorem W_cont (σ ν : ℝ) (n : ℤ) : Continuous (Function.uncurry (W c σ ν n)) :=
  cf_continuous (h.regular_weight σ ν).continuous n

theorem K_deriv (σ ν : ℝ) (n : ℤ) (t s : ℝ) :
    HasDerivAt (fun u => K c σ ν n u s) (-(ν:ℂ) * W c σ ν n t s) t := by
  let z := fun p : ℝ × ℝ => ((p.1,s),p.2)
  have v : Continuous z := (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  have p := cf_parameter (f := fun a => propagator c σ ν a.1 s a.2)
    (g := fun a => -(ν:ℂ)*weighted c σ ν a.1 s a.2)
    ((h.regular σ ν).continuous.comp v)
    (continuous_const.mul ((h.regular_weight σ ν).continuous.comp v))
    (fun y x => h.kernel_deriv σ ν y s x) n t
  unfold slice at p
  simp only [cf_const_mul] at p
  exact p

end Rate

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.K_diagonal
#print axioms MigrationGeometry.Carrier.Evolution.Rate.K_cont
#print axioms MigrationGeometry.Carrier.Evolution.Rate.W_cont
#print axioms MigrationGeometry.Carrier.Evolution.Rate.K_deriv
