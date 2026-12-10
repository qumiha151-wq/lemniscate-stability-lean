import Migration.FourierFallbackMetric

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.PhysicalFallbackSix
open Flow RestartTube

/-- The measured angular jets are compared on the standard angle circle.
The conclusion uses the actual curvature of an immersion of arbitrary circumference. -/
theorem immersion_envelope (h : Fin 6) (t : ℝ) (γ T : ℝ→ℂ) (v w j z d e : ℝ→ℝ) (ρ : ℝ)
    (frame : AngularSlice γ T v w ρ) (dj : ∀x,HasDerivAt w (j x) x) (cj : Continuous j)
    (near : ∀x∈Set.Icc 0 (2*Real.pi),
      |v x-angularJet (source h) 1 t x|≤1/20000 ∧
      |w x-angularJet (source h) 2 t x|≤1/4000 ∧ |j x-angularJet (source h) 3 t x|≤1/800)
    (dz : ∀y,HasDerivAt z (d y) y) (dd : ∀y,HasDerivAt d (e y) y) (ce : Continuous e)
    (pz : z (2*Real.pi*ρ)=z 0) (pd : d (2*Real.pi*ρ)=d 0) :
    let a:=ρ*(source h).arrays.clock
    (∫u in (0:ℝ)..2*Real.pi*ρ,a^4*squareForm 0 (curvature γ (u/ρ))
      (curvatureGradient γ (u/ρ)) (curvatureSecond γ (u/ρ)) (z u) (d u) (e u))≤
      RiccatiRows.EarlyFallback.envelope (fallbackRow h)*∫u in (0:ℝ)..2*Real.pi*ρ,(z u)^2 := by
  let s:=source h
  let c:=s.arrays.clock
  let a:=ρ*c
  have sc:=SourceBatch164to226.arclength_scales s (membership h)
  have pos : 0<a := mul_pos frame.radius sc.1
  have per : a*(source h).arrays.period=2*Real.pi*ρ := by
    calc _ = ρ*(s.arrays.clock*s.arrays.period) := mul_assoc ..
         _ = _ := by rw [sc.2.2.2];ring
  have coord (y : ℝ) : a*y/ρ=c*y := by
    dsimp only [a]
    field_simp [frame.radius.ne']
  have jets (n : ℕ) (f : ℝ→ℝ) (y : ℝ) : a^n*(f (a*y/ρ)/ρ^n)=c^n*f (c*y) := by
    rw [coord]
    dsimp only [a]
    rw [mul_pow]
    field_simp [frame.radius.ne']
  have clos (y : ℝ) (hy : y∈Set.Icc 0 s.arrays.period) :
      |a*(v (a*y/ρ)/ρ)-s.arrays.spatial .v t y|≤1/100000 ∧
      |a^2*(w (a*y/ρ)/ρ^2)-s.arrays.spatial .w t y|≤1/100000 ∧
      |a^3*(j (a*y/ρ)/ρ^3)-s.arrays.spatial .j t y|≤1/100000 := by
    rw [show a*(v (a*y/ρ)/ρ)=c*v (c*y) by simpa only [pow_one] using jets 1 v y,jets 2 w y,jets 3 j y]
    exact angular_neighborhood h t v w j near y hy
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun x=>(frame.turnDeriv x).continuousAt
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun x=>(dj x).continuousAt
  have arg : Continuous (fun u:ℝ=>u/ρ) := continuous_id.div_const ρ
  have est:=rescaled_envelope h a pos t (fun u=>v (u/ρ)/ρ) (fun u=>w (u/ρ)/ρ^2)
    (fun u=>j (u/ρ)/ρ^3) z d e ((cv.comp arg).div_const _) ((cw.comp arg).div_const _)
    ((cj.comp arg).div_const _) clos dz dd ce (by simpa only [per] using pz)
    (by simpa only [per] using pd)
  rw [per] at est
  rw [Physical448to453.curvature_second_of_frame frame dj,
    show curvatureGradient γ=(fun x=>w x/ρ^2) from funext (fun x=>(frame.components x).2),
    show curvature γ=(fun x=>v x/ρ) from funext (fun x=>(frame.components x).1)]
  exact est

end MigrationGeometry.NormalJacobi.Rounding.Input.PhysicalFallbackSix
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.PhysicalFallbackSix.immersion_envelope
