import Migration.FourierActiveMetric
import Migration.FourierFallbackAngular

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input
open Flow RestartTube

/-- A single angular position is used for both the measured and archived
derivatives. The three losses scale with the first, second and third powers
of the verified clock. -/
theorem CertifiedSource.angular_quarter_tube (s : CertifiedSource) (clock : 0<s.arrays.clock ∧ s.arrays.clock≤1/4) (t : ℝ) (v w j : ℝ→ℝ)
    (near : ∀x∈Set.Icc 0 (2*Real.pi),
      |v x-PhysicalFallbackSix.angularJet s 1 t x|≤1/62500 ∧
      |w x-PhysicalFallbackSix.angularJet s 2 t x|≤1/15625 ∧ |j x-PhysicalFallbackSix.angularJet s 3 t x|≤4/15625) :
    ∀y∈Set.Icc 0 s.arrays.period,
      let c:=s.arrays.clock
      |c*v (c*y)-s.arrays.spatial .v t y|≤1/250000 ∧
      |c^2*w (c*y)-s.arrays.spatial .w t y|≤1/250000 ∧
      |c^3*j (c*y)-s.arrays.spatial .j t y|≤1/250000 := by
  let c:=s.arrays.clock
  have ⟨pos,lt⟩:=clock
  have sc : c*s.arrays.period=2*Real.pi := by
    unfold SourceArrays.period
    dsimp only [c]
    field_simp [pos.ne']
  intro y hy
  have arg : c*y∈Set.Icc 0 (2*Real.pi) := ⟨mul_nonneg pos.le hy.1,
    (mul_le_mul_of_nonneg_left hy.2 pos.le).trans (le_of_eq sc)⟩
  obtain ⟨e₁,e₂,e₃⟩:=near (c*y) arg
  have step (n : ℕ) (f : ℝ→ℝ) (a : ℝ) (loss : |f (c*y)-PhysicalFallbackSix.angularJet s n t (c*y)|≤a) :
      |c^n*f (c*y)-spatialField s.arrays.angle s.arrays.angleDen n t c y|≤(1/4:ℝ)^n*a := by
    have eq : spatialField s.arrays.angle s.arrays.angleDen n t c y=c^n*PhysicalFallbackSix.angularJet s n t (c*y) := by
      simp [spatialField,PhysicalFallbackSix.angularJet]
    rw [eq,←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg pos.le n)]
    exact mul_le_mul (pow_le_pow_left₀ pos.le lt n) loss (abs_nonneg _) (by positivity)
  have a:=step 1 v _ e₁
  have b:=step 2 w _ e₂
  have g:=step 3 j _ e₃
  norm_num only [pow_one,one_div,inv_pow] at a b g
  refine ⟨?_,?_,?_⟩
  · exact a.trans (by norm_num)
  · exact b.trans (by norm_num)
  · exact g.trans (by norm_num)

/-- The actual uniform-speed immersion can have arbitrary circumference.
The normalized angular jet is compared with the archived source, and the
length ratio appears explicitly in the quadratic form and derivative term. -/
theorem CertifiedSource.physical_immersion (s : CertifiedSource) (hr : s.row∈allRows)
    (hz : s.arrays.realZero=true) (hw : ResidualWeights s) (n : ℕ) (q : MixedCertificate.Charges)
    (half : n=2*s.row.source ∨ n=2*s.row.source+1) (data : MixedCertificate.rows[n]?=some (some q))
    (clock : 0<s.arrays.clock ∧ s.arrays.clock≤1/4) (t : ℝ) (γ T : ℝ→ℂ) (v w j z z₁ z₂ : ℝ→ℝ) (ρ : ℝ)
    (frame : AngularSlice γ T v w ρ) (dj : ∀x,HasDerivAt w (j x) x) (cj : Continuous j)
    (near : ∀x∈Set.Icc 0 (2*Real.pi),
      |v x-PhysicalFallbackSix.angularJet s 1 t x|≤1/62500 ∧
      |w x-PhysicalFallbackSix.angularJet s 2 t x|≤1/15625 ∧
      |j x-PhysicalFallbackSix.angularJet s 3 t x|≤4/15625)
    (dz : ∀y,HasDerivAt z (z₁ y) y) (dz₁ : ∀y,HasDerivAt z₁ (z₂ y) y) (cz₂ : Continuous z₂)
    (pz : z (2*Real.pi*ρ)=z 0) (pz₁ : z₁ (2*Real.pi*ρ)=z₁ 0) :
    let a:=ρ*s.arrays.clock
    (∫u in (0:ℝ)..2*Real.pi*ρ,a^4*squareForm 0 (curvature γ (u/ρ))
      (curvatureGradient γ (u/ρ)) (curvatureSecond γ (u/ρ)) (z u) (z₁ u) (z₂ u)+
      (1/40-(q.total:ℝ)/MixedCertificate.scale)*((z u)^2+a^2*(z₁ u)^2))
      ≤∫u in (0:ℝ)..2*Real.pi*ρ,(z u)^2 := by
  let c:=s.arrays.clock
  let a:=ρ*c
  have sc : c*s.arrays.period=2*Real.pi := by
    unfold SourceArrays.period
    dsimp only [c]
    field_simp [clock.1.ne']
  have pos : 0<a := mul_pos frame.radius clock.1
  have per : a*s.arrays.period=2*Real.pi*ρ := by
    calc _ = ρ*(s.arrays.clock*s.arrays.period) := mul_assoc ..
         _ = _ := by rw [sc];ring
  have coord (y : ℝ) : a*y/ρ=c*y := by
    dsimp only [a]
    field_simp [frame.radius.ne']
  have jets (n : ℕ) (f : ℝ→ℝ) (y : ℝ) : a^n*(f (a*y/ρ)/ρ^n)=c^n*f (c*y) := by
    rw [coord]
    dsimp only [a]
    rw [mul_pow]
    field_simp [frame.radius.ne']
  have clos (y : ℝ) (hy : y∈Set.Icc 0 s.arrays.period) :
      |a*(v (a*y/ρ)/ρ)-s.arrays.spatial .v t y|≤1/250000 ∧
      |a^2*(w (a*y/ρ)/ρ^2)-s.arrays.spatial .w t y|≤1/250000 ∧
      |a^3*(j (a*y/ρ)/ρ^3)-s.arrays.spatial .j t y|≤1/250000 := by
    rw [show a*(v (a*y/ρ)/ρ)=c*v (c*y) by simpa only [pow_one] using jets 1 v y,jets 2 w y,jets 3 j y]
    exact s.angular_quarter_tube clock t v w j near y hy
  have cv : Continuous v := continuous_iff_continuousAt.mpr (fun x=>(frame.turnDeriv x).continuousAt)
  have cw : Continuous w := continuous_iff_continuousAt.mpr (fun x=>(dj x).continuousAt)
  have arg : Continuous (fun u:ℝ=>u/ρ) := continuous_id.div_const ρ
  have est:=s.physical_rescaled hr hz hw n q half data a pos t (fun u=>v (u/ρ)/ρ) (fun u=>w (u/ρ)/ρ^2)
    (fun u=>j (u/ρ)/ρ^3) z z₁ z₂ ((cv.comp arg).div_const _) ((cw.comp arg).div_const _)
    ((cj.comp arg).div_const _) clos dz dz₁ cz₂ (by simpa only [per] using pz)
    (by simpa only [per] using pz₁)
  rw [per] at est
  rw [Physical448to453.curvature_second_of_frame frame dj,
    show curvatureGradient γ=(fun x=>w x/ρ^2) from funext (fun x=>(frame.components x).2),
    show curvature γ=(fun x=>v x/ρ) from funext (fun x=>(frame.components x).1)]
  exact est

end MigrationGeometry.NormalJacobi.Rounding.Input
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CertifiedSource.physical_immersion
