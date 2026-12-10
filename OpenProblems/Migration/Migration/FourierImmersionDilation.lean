import Migration.FourierPhysicalMetric

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Physical448to453
open Flow RestartTube

theorem curvature_second_of_frame {γ T : ℝ→ℂ} {v w j : ℝ→ℝ} {ρ : ℝ}
    (frame : AngularSlice γ T v w ρ) (dw : ∀x,HasDerivAt w (j x) x) :
    curvatureSecond γ=(fun x=>j x/ρ^3) := by
  funext x
  have speed_eq : speed γ x=ρ := by
    rw [speed,frame.velocity,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos frame.radius,frame.unit,mul_one]
  rw [curvatureSecond,arcDerivative,show curvatureGradient γ=(fun y=>w y/ρ^2) from funext (fun y=>(frame.components y).2),
    ((dw x).div_const (ρ^2)).deriv,speed_eq]
  simp only [smul_eq_mul]
  ring

/-- The actual uniform-speed immersion can have arbitrary circumference.
The normalized angular jet is compared with the archived source, and the
length ratio appears explicitly in the quadratic form and derivative term. -/
theorem immersion_rescaled (h : Fin 6) (t : ℝ) (γ T : ℝ→ℂ) (v w j z z₁ z₂ : ℝ→ℝ) (ρ : ℝ)
    (frame : AngularSlice γ T v w ρ) (dj : ∀x,HasDerivAt w (j x) x) (cj : Continuous j)
    (near : ∀y∈Set.Icc 0 (source h).arrays.period,
      let c:=(source h).arrays.clock
      |c*v (c*y)-(source h).arrays.spatial .v t y|≤1/100000 ∧
      |c^2*w (c*y)-(source h).arrays.spatial .w t y|≤1/100000 ∧
      |c^3*j (c*y)-(source h).arrays.spatial .j t y|≤1/100000)
    (dz : ∀y,HasDerivAt z (z₁ y) y) (dz₁ : ∀y,HasDerivAt z₁ (z₂ y) y) (cz₂ : Continuous z₂)
    (pz : z (2*Real.pi*ρ)=z 0) (pz₁ : z₁ (2*Real.pi*ρ)=z₁ 0) :
    let a:=ρ*(source h).arrays.clock
    (∫u in (0:ℝ)..2*Real.pi*ρ,a^4*squareForm 0 (curvature γ (u/ρ))
      (curvatureGradient γ (u/ρ)) (curvatureSecond γ (u/ρ)) (z u) (z₁ u) (z₂ u)+
      (1/40-((charge h).total:ℝ)/MixedCertificate.scale)*((z u)^2+a^2*(z₁ u)^2))
      ≤∫u in (0:ℝ)..2*Real.pi*ρ,(z u)^2 := by
  let c:=(source h).arrays.clock
  let a:=ρ*c
  have old : source h∈SourceBatch170to226.sources :=
    List.mem_of_mem_drop (show source h∈SourceBatch170to226.sources.drop _ from verified h)
  have hall : source h∈SourceBatch164to226.sources := List.mem_append.mpr (Or.inr old)
  have sc:=SourceBatch164to226.arclength_scales (source h) hall
  have pos : 0<a := mul_pos frame.radius sc.1
  have per : a*(source h).arrays.period=2*Real.pi*ρ := by
    calc _ = ρ*((source h).arrays.clock*(source h).arrays.period) := mul_assoc ..
         _ = _ := by rw [sc.2.2.2];ring
  have coord (y : ℝ) : a*y/ρ=c*y := by
    dsimp only [a]
    field_simp [frame.radius.ne']
  have jets (n : ℕ) (f : ℝ→ℝ) (y : ℝ) : a^n*(f (a*y/ρ)/ρ^n)=c^n*f (c*y) := by
    rw [coord]
    dsimp only [a]
    rw [mul_pow]
    field_simp [frame.radius.ne']
  have clos (y : ℝ) (hy : y∈Set.Icc 0 (source h).arrays.period) :
      |a*(v (a*y/ρ)/ρ)-(source h).arrays.spatial .v t y|≤1/100000 ∧
      |a^2*(w (a*y/ρ)/ρ^2)-(source h).arrays.spatial .w t y|≤1/100000 ∧
      |a^3*(j (a*y/ρ)/ρ^3)-(source h).arrays.spatial .j t y|≤1/100000 := by
    rw [show a*(v (a*y/ρ)/ρ)=c*v (c*y) by simpa only [pow_one] using jets 1 v y,jets 2 w y,jets 3 j y]
    exact near y hy
  have cv : Continuous v := continuous_iff_continuousAt.mpr (fun x=>(frame.turnDeriv x).continuousAt)
  have cw : Continuous w := continuous_iff_continuousAt.mpr (fun x=>(dj x).continuousAt)
  have arg : Continuous (fun u:ℝ=>u/ρ) := continuous_id.div_const ρ
  have est:=periodic_bound_rescaled h a pos t (fun u=>v (u/ρ)/ρ) (fun u=>w (u/ρ)/ρ^2)
    (fun u=>j (u/ρ)/ρ^3) z z₁ z₂ ((cv.comp arg).div_const _) ((cw.comp arg).div_const _)
    ((cj.comp arg).div_const _) clos dz dz₁ cz₂ (by simpa only [per] using pz)
    (by simpa only [per] using pz₁)
  rw [per] at est
  rw [curvature_second_of_frame frame dj,
    show curvatureGradient γ=(fun x=>w x/ρ^2) from funext (fun x=>(frame.components x).2),
    show curvature γ=(fun x=>v x/ρ) from funext (fun x=>(frame.components x).1)]
  exact est

end MigrationGeometry.NormalJacobi.Rounding.Input.Physical448to453
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Physical448to453.immersion_rescaled
