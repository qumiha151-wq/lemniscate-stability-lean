import Migration.Carrier.Evolution.KernelODE

/-! # The differentiated kernel is convolution by the actual rate on the slow frequency line -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d : ℝ} {c : ℝ × ℝ → ℝ} {s t r x : ℝ} {σ ν : ℝ}

def coef (c : ℝ × ℝ → ℝ) (y : ℝ) (n : ℤ) := cf 0 (fun x => (c (y,x):ℂ)) n

namespace Rate
variable (h : Rate c A B d)
include h

theorem coefficient_family : SmoothFamily (fun z => (c z:ℂ)) :=
  ⟨Complex.ofRealCLM.contDiff.comp h.smooth,fun t x => congrArg Complex.ofReal (h.period t x)⟩

theorem coefficient_bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc A B, ∀ n,
    wt n ^ k * ‖coef c t n‖ ≤ C * kernel n :=
  h.coefficient_family.majorant isCompact_Icc k

theorem coef_cont (n : ℤ) : Continuous (fun t => coef c t n) :=
  cf_continuous h.coefficient_family.smooth.continuous n

theorem rate_cell (t : ℝ) : SmoothCell (fun x => (c (t,x):ℂ)) :=
  ⟨h.coefficient_family.cyc t,h.coefficient_family.smooth_slice t⟩

theorem kernel_product (σ ν t s : ℝ) (n : ℤ) :
    HasSum (fun m => coef c (σ*t) m * K c σ ν (n-m) t s) (W c σ ν n t s) := by
  have a : Continuous (propagator c σ ν t s) :=
    (h.regular σ ν).continuous.comp ((continuous_const (y := (t,s))).prodMk continuous_id)
  exact (h.rate_cell (σ*t)).product a 0 n

end Rate

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.coefficient_bound
#print axioms MigrationGeometry.Carrier.Evolution.Rate.coef_cont
#print axioms MigrationGeometry.Carrier.Evolution.Rate.kernel_product
