import Migration.Carrier.CellDifferentiation

/-! # Exact curvature and bending energy of the normal graph -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

def curveEnergy (γ : ℝ → ℂ) (θ : ℝ → ℝ) :=
  ∫ s in (0:ℝ)..2*π, (deriv θ s / ‖deriv γ s‖)^2/2 * ‖deriv γ s‖
namespace Jet
variable (V : Jet) {s t r : ℝ}

def aa (s : ℝ) := -(k s * V.v s)
def ax (s : ℝ) := -(p s * V.v s + k s * V.u s)
def det2 (s : ℝ) := V.aa s * V.w s - V.u s * V.ax s
def metric (t s : ℝ) := V.along t s^2 + V.across t s^2
def det (t s : ℝ) := k s * V.metric t s + t * V.w s + t^2 * V.det2 s
def density (t s : ℝ) := V.det t s ^2 / 2 * (1 / V.speed t s ^5)

theorem speed_sq (t s : ℝ) : V.speed t s ^2 = V.metric t s :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem metric_pos (a : 0 < V.along t s) : 0 < V.metric t s := by
  unfold metric; positivity

theorem along_d (t s : ℝ) : HasDerivAt (V.along t) (t * V.ax s) s := by
  apply ((((k_d s).mul (V.dv s)).const_mul t).const_sub 1).congr_deriv
  unfold ax; ring

theorem across_d (t s : ℝ) : HasDerivAt (V.across t) (t * V.w s) s :=
  (V.du s).const_mul _

theorem angle_d (a : 0 < V.along t s) :
    HasDerivAt (V.angle t) (V.det t s / V.metric t s) s := by
  apply ((heading_d s).add (((V.across_d t s).div (V.along_d t s) a.ne').arctan)).congr_deriv
  have h : 1+(V.across t s/V.along t s)^2 = V.metric t s / V.along t s^2 := by
    unfold metric; field_simp
  have p := V.metric_pos a
  simp only [Pi.div_apply,h,det]
  field_simp
  simp only [along,across,det2,aa]
  ring

theorem density_eq (a : 0 < V.along t s) :
    (deriv (V.angle t) s / ‖deriv (V.graph t) s‖)^2/2 * ‖deriv (V.graph t) s‖ =
      V.density t s := by
  have p := V.speed_pos a
  rw [(V.angle_d a).deriv,V.norm_d a,← V.speed_sq,density]
  field_simp

theorem graph_energy (a : ∀ s, 0 < V.along t s) :
    curveEnergy (V.graph t) (V.angle t) = ∫ s in (0:ℝ)..2*π, V.density t s := by
  unfold curveEnergy
  exact intervalIntegral.integral_congr fun s _ => V.density_eq (a s)

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.angle_d
#print axioms MigrationGeometry.Carrier.Jet.graph_energy
