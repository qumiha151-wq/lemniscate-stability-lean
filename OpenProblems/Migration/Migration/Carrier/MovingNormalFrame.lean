import Migration.Carrier.MovingHorizontal

/-! # Frame field of a normal graph with a nonconstant complex amplitude -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Vertical
variable (V : Jet) (x : ℝ)

def I₀ := Complex.I * (V.v x:ℂ)
def I₁ := Complex.I * (V.u x:ℂ)
def I₂ := Complex.I * (V.w x:ℂ)
def I₃ := Complex.I * (V.z x:ℂ)

theorem I₀_d : HasDerivAt (I₀ V) (I₁ V x) x := (V.dv x).ofReal_comp.const_mul _
theorem I₁_d : HasDerivAt (I₁ V) (I₂ V x) x := (V.du x).ofReal_comp.const_mul _
theorem I₂_d : HasDerivAt (I₂ V) (I₃ V x) x := (V.dw x).ofReal_comp.const_mul _

def dressed (Z : ℝ → ℂ) (V : Jet) (x : ℝ) := Z x * N x * (V.v x:ℂ)

theorem dressed_frame {Z : ℝ → ℂ} (d : ContDiff ℝ ∞ Z) :
    frame (dressed Z V) x = Z x * ratio V x + deriv Z x * I₀ V x := by
  have g := ((fast d x).mul (N_d x)).mul (V.dv x).ofReal_comp
  simp only [Pi.mul_def] at g
  unfold dressed
  rw [frame,g.deriv,N,ratio,pair,Complex.ofReal_neg,Complex.ofReal_mul,I₀]
  have l : T x * conj (T x) = 1 := by rw [Complex.mul_conj',T_norm]; simp
  linear_combination (Z x * (-(k x:ℂ) * V.v x + Complex.I*V.u x) +
    deriv Z x * (Complex.I*V.v x)) * l

theorem dressed_smooth {Z : ℝ → ℂ} (d : ContDiff ℝ ∞ Z) (c : ContDiff ℝ ∞ V.v) :
    ContDiff ℝ ∞ (dressed Z V) :=
  (d.mul (contDiff_const.mul T_smooth)).mul (Complex.ofRealCLM.contDiff.comp c)

end Vertical

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Vertical.dressed_frame
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.dressed_smooth
