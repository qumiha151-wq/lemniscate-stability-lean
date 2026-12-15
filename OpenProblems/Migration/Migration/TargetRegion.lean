import Migration.TargetRoof
import Migration.TargetOscillation

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {D : Panel}

def deviation (D : Panel) (x : ℝ) := D.f 0 x + Real.pi/2 - wave x

/-- An open neighbourhood is available at the terminal end. The sixth
frequency in this comparison is 11. No positions are sampled. -/
structure Region (D : Panel) : Prop where
  radius : D.ρ 0 ≤ 87/10
  anchor : (D.b 0).im ≤ -(281/100)
  rms : (∫ x in (0:ℝ)..period, deviation D x ^ 2) ≤ period * (1/800)^2

def difference (D : Panel) (x : ℝ) := (D.Y 0 x).im / D.ρ 0 - roof x
def rate (D : Panel) (x : ℝ) :=
  (direction (D.f 0 x)).im - (centreDir D.f 0).im - deriv roof x

theorem difference_periodic (D : Panel) : Function.Periodic (difference D) period := by
  have per : Function.Periodic (D.Y 0) period := (raw_properties D.sf D.sr D.sb D.pf).2.2.2.1 0
  intro x
  rw [difference,difference,roof_periodic x,per x]

theorem difference_rate (D : Panel) (x : ℝ) : HasDerivAt (difference D) (rate D x) x := by
  have eq := (raw_properties D.sf D.sr D.sb D.pf).2.2.2.2 0 x
  have vel : HasDerivAt (fun y => (D.Y 0 y).im / D.ρ 0)
      ((direction (D.f 0 x)).im - (centreDir D.f 0).im) x := by
    apply ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x eq).div_const (D.ρ 0)).congr_deriv
    change ((D.ρ 0:ℂ)*(direction (D.f 0 x)-centreDir D.f 0)).im / D.ρ 0 = _
    rw [Complex.mul_im,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,mul_div_cancel_left₀ _ (D.hr 0 D.start).ne']
  exact vel.sub (roof_deriv x).differentiableAt.hasDerivAt

private theorem vertical (x : ℝ) :
    (direction x).im = -Real.cos (x + Real.pi/2) := by
  rw [direction,Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.add_im,Complex.ofReal_im,
    Complex.mul_im,Complex.I_im,Complex.I_re,Complex.ofReal_re,mul_one,mul_zero,add_zero,zero_add]
  simp [Real.cos_add]

theorem rate_bound (small : ‖centreDir D.f 0‖ ≤ 1/10^18)
    (x : ℝ) (hx : x ∈ Icc 0 period) :
    |rate D x| ≤ |deviation D x| + 1/10000 := by
  have m := (Complex.abs_im_le_norm _).trans small
  obtain ⟨m₁,m₂⟩ := abs_le.mp m
  obtain ⟨h₁,h₂⟩ := abs_le.mp (projection hx)
  obtain ⟨u₁,u₂⟩ := abs_le.mp (Real.abs_cos_sub_cos_le (D.f 0 x+Real.pi/2) (wave x))
  rw [rate,vertical,deviation]
  apply abs_le.mpr
  constructor <;> linarith only [m₁,m₂,h₁,h₂,u₁,u₂]

theorem Region.below (h : Region D) (small : ‖centreDir D.f 0‖ ≤ 1/10^18) (x : ℝ) :
    (D.Y 0 x).im ≤ -(7/1000) := by
  have cd : Continuous (deviation D) :=
    ((show Continuous (D.f 0) from D.sf.continuous.comp
      ((continuous_const (y:=0)).prodMk continuous_id)).add continuous_const).sub wave_smooth.continuous
  have e := rms_oscillation (difference_periodic D) (difference_rate D) cd
    (rate_bound small) h.rms x
  have a : D.Y 0 0 = D.b 0 := (raw_properties D.sf D.sr D.sb D.pf).2.2.1 0
  rw [difference,difference,a] at e
  have p : 0 < D.ρ 0 := D.hr 0 D.start
  have z : (D.Y 0 x).im - (D.b 0).im ≤ (317/1000 + 189/40000) * D.ρ 0 := by
    rw [← div_le_iff₀ p,sub_div]
    linarith only [e,origin,roof_cap x]
  linarith only [z,h.radius,h.anchor]

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.difference_periodic
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.difference_rate
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.rate_bound
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Target.Region.below
