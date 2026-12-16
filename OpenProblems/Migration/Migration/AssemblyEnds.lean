import Migration.AssemblyTarget

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- Boundary conditions in time order from right (start) to left (finish). -/
def ends (x y : Boundary) (q : Table) :=
  same y.t SpectralCap.origin && near x.t q &&
  decide (y.r=8*(Time.base:ℤ) ∧ 5652428*(Time.base:ℤ) ≤ y.z*10^8 ∧
    x.r*100 ≤ 869*(Time.base:ℤ) ∧ x.z*1000 ≤ -2811*(Time.base:ℤ))

structure Endpoints (x y : Boundary) : Prop where
  start : ∀ a : ℝ, y.angle (correction a 453) = Seed.phi a
  target : (∫ z in (0:ℝ)..period, (x.angle 0 z + Real.pi/2 - Target.wave z)^2) ≤ period*(1/800)^2
  rs : y.radius = 8
  zs : 5652428/10^8 ≤ y.height
  re : x.radius ≤ 869/100
  ze : x.height ≤ -(2811/1000)

theorem endpoints {x y : Boundary} {q : Table} (a : ends x y q = true) : Endpoints x y := by
  simp only [ends,Bool.and_eq_true,same_eq,decide_eq_true_eq] at a
  obtain ⟨⟨e,b⟩,r,z,u,v⟩ := a
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro t
    funext s
    rw [Boundary.angle,e,SpectralCap.start,correction,if_pos rfl,Seed.Fine.exact_angle,Seed.phi]
    ring
  · simpa only [Boundary.angle,zero_mul,sub_zero,sub_add_cancel] using near_energy b
  · rw [Boundary.radius,div_eq_iff Time.base_pos.ne']
    exact_mod_cast r
  · rw [Boundary.height,div_le_div_iff₀ (by norm_num) Time.base_pos]
    exact_mod_cast z
  · rw [Boundary.radius,div_le_div_iff₀ Time.base_pos (by norm_num)]
    exact_mod_cast u
  · rw [Boundary.height,←neg_div,div_le_div_iff₀ Time.base_pos (by norm_num)]
    exact_mod_cast v

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly.endpoints
