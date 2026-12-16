import PenalizedMigration.BasinSelf

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Flow
namespace Four

/-! A curve of derivatives and its derivative form a pair. Iterating the
construction keeps the chain rule visible, including the speed factors. -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def pair (g : ℝ → E) (x : ℝ) := (g x,deriv g x)
def prolong (u : E → F) (p : E × E) := (fderiv ℝ u p.1) p.2

theorem pair_smooth {g : ℝ → E} (s : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (pair g) :=
  s.prodMk (contDiff_infty_iff_deriv.mp s).2

theorem prolong_smooth {u : E → F} {p : E × E} (c : ContDiffAt ℝ ∞ u p.1) :
    ContDiffAt ℝ ∞ (prolong u) p := by
  have d : ContDiffAt ℝ ∞ (fderiv ℝ u) p.1 := c.fderiv_right (by simp)
  exact (d.comp p contDiffAt_fst).clm_apply contDiffAt_snd

theorem prolong_eq {u : E → F} {g : ℝ → E} (s : ContDiff ℝ ∞ g)
    {x : ℝ} (c : ContDiffAt ℝ ∞ u (g x)) :
    deriv (u ∘ g) x = prolong u (pair g x) :=
  (((c.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt x
    (s.differentiable (by simp) x).hasDerivAt).deriv

abbrev Second := ℂ × ℂ
abbrev Third := Second × Second
abbrev Fourth := Third × Third

def invSpeed (v : ℂ) := ‖v‖⁻¹
def unit (v : ℂ) := invSpeed v • v
def bend (p : Second) := (conj (unit p.1) * prolong unit p).im / ‖p.1‖
def grad (p : Third) := invSpeed p.1.1 • prolong bend p
def high (p : Fourth) := invSpeed p.1.1.1 • prolong grad p

theorem smooth_inv {v : ℂ} (pv : v ≠ 0) : ContDiffAt ℝ ∞ invSpeed v :=
  ((contDiffAt_id (𝕜:=ℝ)).norm ℝ pv).inv (norm_ne_zero_iff.mpr pv)

theorem smooth_unit {v : ℂ} (pv : v ≠ 0) : ContDiffAt ℝ ∞ unit v :=
  (smooth_inv pv).smul contDiffAt_id

theorem smooth_bend {p : Second} (pv : p.1 ≠ 0) : ContDiffAt ℝ ∞ bend p := by
  have a : ContDiffAt ℝ ∞ (fun q : Second => unit q.1) p :=
    (smooth_unit pv).comp p contDiffAt_fst
  have b : ContDiffAt ℝ ∞ (prolong unit) p := prolong_smooth (smooth_unit pv)
  exact (Complex.imCLM.contDiff.contDiffAt.comp p
    ((Complex.conjCLE.contDiff.contDiffAt.comp p a).mul b)).div
      (contDiffAt_fst.norm ℝ pv) (norm_ne_zero_iff.mpr pv)

theorem smooth_grad {p : Third} (pv : p.1.1 ≠ 0) : ContDiffAt ℝ ∞ grad p := by
  have a : ContDiffAt ℝ ∞ (fun q : Third => invSpeed q.1.1) p :=
    ((show ContDiffAt ℝ ∞ (fun q : Third => q.1.1) p by fun_prop).norm ℝ pv).inv
      (norm_ne_zero_iff.mpr pv)
  exact a.smul (prolong_smooth (smooth_bend pv))

theorem smooth_high {p : Fourth} (pv : p.1.1.1 ≠ 0) : ContDiffAt ℝ ∞ high p := by
  have a : ContDiffAt ℝ ∞ (fun q : Fourth => invSpeed q.1.1.1) p :=
    ((show ContDiffAt ℝ ∞ (fun q : Fourth => q.1.1.1) p by fun_prop).norm ℝ pv).inv
      (norm_ne_zero_iff.mpr pv)
  exact a.smul (prolong_smooth (smooth_grad pv))

end Four

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Four.prolong_eq
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Four.smooth_high
