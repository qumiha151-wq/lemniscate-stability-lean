import Migration.InitialMeanFast
import Migration.ScalarIntegrals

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

open Flow GeometricRate ProjectedAngle


open ExactInitial.Packed
namespace Moments

set_option maxHeartbeats 1800000

/-- Avoid recursion on the degree of the underlying trigonometric
polynomial. One multiplication of packed integers serves all modes. -/
def poly (g : Table) : ℕ → Pair
  | 0 => pairScalar 1
  | n+1 => pairMul (poly g n) (asPair g)

def stats (g : Table) : ℕ → StatsPair
  | 0 => (.scalar 1,.scalar 0)
  | n+1 => timesPair (stats g n) (directPair 640 g)

theorem stats_eq (g : Table) (n : ℕ) : summaryPair 640 (poly g n) = stats g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have mult (u v : Pair) : summaryPair 640 (pairMul u v) =
        timesPair (summaryPair 640 u) (summaryPair 640 v) := rfl
    have sig : summaryPair 640 (asPair g) = directPair 640 g := by
      simp only [summaryPair,asPair,project_summary,directPair]
    rw [poly,stats,mult,ih,sig]

theorem power_signal (g : Table) (n : ℕ) (x : ℝ) :
    carrier (-((64*n:ℕ):ℤ)) x * pairValue (poly g n) x = (g.signal (-64) x)^n := by
  induction n with
  | zero => simp [poly,carrier]
  | succ n ih =>
    rw [poly,value_pairMul,show -((64*(n+1):ℕ):ℤ) = -((64*n:ℕ):ℤ) + -64 by omega,
      carrier_add,pow_succ,← ih,← Table.asPair_value (-64) g x]
    ring

def template (g : Table) (x : ℝ) := (g.signal (-64) x).re / 2^30

theorem template_cont (g : Table) : Continuous (template g) :=
  (Complex.continuous_re.comp (Table.wave_continuous _ _ g)).div_const _

theorem real_power (g : Table) (hg : ∀ x, g.signal (-64) x = star (g.signal (-64) x))
    (n : ℕ) (x : ℝ) :
    (((template g x)^n:ℝ):ℂ) =
      (carrier (-((64*n:ℕ):ℤ)) x * pairValue (poly g n) x) / (2:ℂ)^(30*n) := by
  have e := hg x
  rw [Complex.star_def] at e
  rw [power_signal,template,Complex.ofReal_pow,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.conj_eq_iff_re.mp e.symm,div_pow,pow_mul]

end Moments


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Moments.stats_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Moments.power_signal
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Moments.template_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Moments.real_power
