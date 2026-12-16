import PenalizedMigration.BasinHeading
import PenalizedMigration.BasinAnchored

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Flow RestartTube

def curvatureJet (γ : ℝ → ℂ) (r x : ℝ) : ℝ := r^3*curvatureSecond γ x

variable {γ y : ℝ → ℂ} {f g : ℝ → ℝ} {r R : ℝ}

theorem initial_direction (p : Chart γ r f) :
    tangent γ 0 = direction (f 0) :=
  (geometric_frame (γ:=γ) p.2.2.2.1 p.1 (fun x => (p.2.2.2.2 x).deriv) 0 0).1

theorem third (p : Chart γ r f) : iteratedDeriv 3 f = curvatureJet γ r := by
  obtain ⟨pos,_,_,sm,v⟩ := p
  have eq (x : ℝ) := (v x).deriv
  have speed_eq (x : ℝ) : speed γ x = r := by
    rw [speed,eq,norm_mul,ProjectedAngle.unit_direction,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos pos]
  have B : AngularSlice γ (fun y => direction (f y)) (iteratedDeriv 1 f) (iteratedDeriv 2 f) r := by
    refine ⟨pos,eq,fun y => ProjectedAngle.unit_direction _,fun y => direction_rate ?_,diff_jet sm 1⟩
    simpa only [iteratedDeriv_zero] using diff_jet sm 0 y
  have ks := funext (fun y => (B.components y).2)
  funext x
  rw [curvatureJet,curvatureSecond,arcDerivative,speed_eq,ks,
    ((diff_jet sm 2 x).div_const (r^2)).deriv]
  simp only [smul_eq_mul]
  field_simp

theorem third_gap (p : Chart γ r f) (q : Chart y R g) :
    iteratedDeriv 3 (align f g - f) = curvatureJet y R - curvatureJet γ r := by
  have sm : ContDiff ℝ 3 (align f g) := (align_chart q f).2.2.2.1.of_le (by decide)
  have sf : ContDiff ℝ 3 f := p.2.2.2.1.of_le (by decide)
  funext x
  rw [iteratedDeriv_sub sm.contDiffAt sf.contDiffAt,align_third q.2.2.2.1,
    third p,third q,Pi.sub_apply]

def JetNear (γ : ℝ → ℂ) (r δ : ℝ) (y : ℝ → ℂ) (R : ℝ) : Prop :=
  dist (y 0) (γ 0) < δ ∧ |R-r| < δ ∧ dist (tangent y 0) (tangent γ 0) < δ ∧
    energy (curvatureJet y R - curvatureJet γ r) < δ^2

theorem jet_window (p : Chart γ r f) {e : ℝ} (he : 0<e) :
    ∃ δ, 0<δ ∧ δ ≤ e ∧ ∀ (y : ℝ → ℂ) (R : ℝ) (g : ℝ → ℝ),
      Chart y R g → JetNear γ r δ y R → Nearby (γ 0) r f e y R (align f g) := by
  have hp : 0 < cost := zero_lt_one.trans_le cost_ge
  let a := e/cost
  have ha : 0<a := div_pos he hp
  have le : a ≤ e := div_le_self he.le cost_ge
  obtain ⟨d,hd,b⟩ := initial_gap ha
  have ge : min d a ≤ e := (min_le_right _ _).trans le
  refine ⟨min d a,lt_min hd ha,ge,?_⟩
  rintro z s k q ⟨v,w,i,j⟩
  have alignedChart := align_chart q f
  refine ⟨alignedChart,v.trans_le ge,w.trans_le ge,?_⟩
  rw [initial_direction p,initial_direction q] at i
  have first := b f k (i.trans_le (min_le_left _ _))
  have last : energy (iteratedDeriv 3 (align f k - f)) < a^2 := by
    rw [third_gap p q]
    exact j.trans_le (pow_le_pow_left₀ (lt_min hd ha).le (min_le_right _ _) _)
  have m := anchored (alignedChart.2.2.1.sub p.2.2.1)
    (alignedChart.2.2.2.1.sub p.2.2.2.1) ha first last
  rwa [show cost*a=e from mul_div_cancel₀ _ hp.ne'] at m

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.third
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.third_gap
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.jet_window
