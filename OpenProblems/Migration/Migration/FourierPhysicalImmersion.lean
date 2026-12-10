import Migration.FourierPhysicalHalves448to453
import Migration.EquiarclengthTube

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Physical448to453
open Flow RestartTube

private theorem curvature_second {γ T : ℝ→ℂ} {v w j : ℝ→ℝ} {ρ : ℝ}
    (frame : AngularSlice γ T v w ρ) (dj : ∀x,HasDerivAt w (j x) x) (x : ℝ) :
    arcDerivative γ (curvatureGradient γ) x=j x/ρ^3 := by
  have speed_eq : speed γ x=ρ := by
    rw [speed,frame.velocity,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos frame.radius,frame.unit,mul_one]
  rw [arcDerivative,show curvatureGradient γ=(fun y=>w y/ρ^2) from funext (fun y=>(frame.components y).2),
    ((dj x).div_const (ρ^2)).deriv,speed_eq]
  simp only [smul_eq_mul]
  ring

private theorem scaled_error {u R k : ℝ} (hR : 0<R) (e : |u-R*k|≤R/100000) :
    |u/R-k|≤1/100000 := by
  have eq : u/R-k=(u-R*k)/R := by field_simp
  rw [eq,abs_div,abs_of_pos hR]
  apply (div_le_iff₀ hR).2
  linarith only [e]

/-- On an actual uniform-speed immersed curve of the matched circumference,
angular derivative errors imply the charged periodic bound for its intrinsic
curvature and its first two arclength derivatives. -/
theorem immersion_bound (h : Fin 6) (t : ℝ) (γ T : ℝ→ℂ) (v w j z z₁ z₂ : ℝ→ℝ) (ρ : ℝ)
    (frame : AngularSlice γ T v w ρ) (dj : ∀x,HasDerivAt w (j x) x) (cj : Continuous j)
    (matched : ρ*(source h).arrays.clock=1)
    (near : ∀y∈Set.Icc 0 (2*Real.pi*ρ),
      |v ((source h).arrays.clock*y)-ρ*(source h).arrays.spatial .v t y|≤ρ/100000 ∧
      |w ((source h).arrays.clock*y)-ρ^2*(source h).arrays.spatial .w t y|≤ρ^2/100000 ∧
      |j ((source h).arrays.clock*y)-ρ^3*(source h).arrays.spatial .j t y|≤ρ^3/100000)
    (dz : ∀y,HasDerivAt z (z₁ y) y) (dz₁ : ∀y,HasDerivAt z₁ (z₂ y) y) (cz₂ : Continuous z₂)
    (pz : z (2*Real.pi*ρ)=z 0) (pz₁ : z₁ (2*Real.pi*ρ)=z₁ 0) :
    (∫y in (0:ℝ)..(2*Real.pi*ρ),
      squareForm 0 (curvature γ ((source h).arrays.clock*y))
        (curvatureGradient γ ((source h).arrays.clock*y))
        (arcDerivative γ (curvatureGradient γ) ((source h).arrays.clock*y))
        (z y) (z₁ y) (z₂ y)+(1/40-((charge h).total:ℝ)/MixedCertificate.scale)*((z y)^2+(z₁ y)^2))
      ≤∫y in (0:ℝ)..(2*Real.pi*ρ),(z y)^2 := by
  let c:=(source h).arrays.clock
  have hc : c≠0 := by
    intro hz
    change ρ*c=1 at matched
    rw [hz,mul_zero] at matched
    norm_num at matched
  have per : (source h).arrays.period=2*Real.pi*ρ := by
    apply (div_eq_iff hc).2
    change ρ*c=1 at matched
    rw [mul_assoc,matched,mul_one]
  have cv : Continuous v := continuous_iff_continuousAt.mpr (fun x=>(frame.turnDeriv x).continuousAt)
  have cw : Continuous w := continuous_iff_continuousAt.mpr (fun x=>(dj x).continuousAt)
  have arg : Continuous (fun y:ℝ=>c*y) := continuous_const.mul continuous_id
  have clos (y : ℝ) (hy : y∈Set.Icc 0 (source h).arrays.period) := by
    rw [per] at hy
    have q:=near y hy
    exact And.intro (scaled_error frame.radius q.1)
      (And.intro (scaled_error (pow_pos frame.radius 2) q.2.1) (scaled_error (pow_pos frame.radius 3) q.2.2))
  have est:=periodic_bound h t (fun y=>v (c*y)/ρ) (fun y=>w (c*y)/ρ^2) (fun y=>j (c*y)/ρ^3)
    z z₁ z₂ ((cv.comp arg).div_const _) ((cw.comp arg).div_const _) ((cj.comp arg).div_const _)
    clos dz dz₁ cz₂ (by simpa only [per] using pz) (by simpa only [per] using pz₁)
  rw [per] at est
  rw [show arcDerivative γ (curvatureGradient γ)=(fun x=>j x/ρ^3) from funext (curvature_second frame dj),
    show curvatureGradient γ=(fun x=>w x/ρ^2) from funext (fun x=>(frame.components x).2),
    show curvature γ=(fun x=>v x/ρ) from funext (fun x=>(frame.components x).1)]
  exact est

end MigrationGeometry.NormalJacobi.Rounding.Input.Physical448to453
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Physical448to453.immersion_bound
