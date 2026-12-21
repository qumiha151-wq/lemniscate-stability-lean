import Migration.Carrier.SecondDifference

/-! # A quantitative Floquet estimate with an explicit quadratic dependence on the multiplier -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {F H : ℝ → ℂ} {μ z : ℂ} {s : ℝ} {V W : Jet}

def pairC (f g : ℝ → ℝ) (s : ℝ) : ℂ := ⟨f s,g s⟩

def Quasi (μ : ℂ) (F : ℝ → ℂ) := ∀ s, F (s+2*π) = μ * F s

namespace Jet

def value (V W : Jet) := pairC V.v W.v
def image (V W : Jet) := pairC V.J W.J

theorem value_cont (V W : Jet) : Continuous (value V W) := by
  have h : value V W = fun s => (V.v s : ℂ) + (W.v s : ℂ) * Complex.I := by
    funext s
    apply Complex.ext <;> simp [value,pairC]
  rw [h]
  exact (Complex.continuous_ofReal.comp V.cv).add
    ((Complex.continuous_ofReal.comp W.cv).mul continuous_const)

theorem multiplier_sq (q : Quasi μ F) (s : ℝ) : diff2 F s = (μ-1)^2 * F s := by
  unfold diff2
  rw [q,q]
  ring

theorem bloch_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ V W : Jet, ∀ μ : ℂ, Quasi μ (value V W) →
      ∀ s ∈ Icc 0 (2*π), ‖μ-1‖^2 * ‖value V W s‖ ≤
        C * (area (6*π) V.J + area (6*π) W.J) := by
  obtain ⟨C,p,e⟩ := second_estimate
  refine ⟨C,p,fun V W μ q s u => ?_⟩
  rw [← norm_pow,← norm_mul,← multiplier_sq q,mul_add]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (e V s u) (e W s u))

theorem periodic_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ V W : Jet, V.Centered → W.Centered →
      ∀ s, ‖value V W s‖ ≤ C * (area (2*π) V.J + area (2*π) W.J) := by
  obtain ⟨C,p,e⟩ := uniform_inverse
  refine ⟨C,p,fun V W h j s => ?_⟩
  rw [mul_add]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (e V h s) (e W j s))

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.periodic_estimate
#print axioms MigrationGeometry.Carrier.Jet.bloch_estimate
