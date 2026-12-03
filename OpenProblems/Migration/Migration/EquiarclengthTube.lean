import Migration.ClosedProjectionForce
import Migration.RestartTube

noncomputable section
open Set
namespace MigrationGeometry.RestartTube
open Flow

/-- An actual immersion in the uniform arclength coordinate, together with
its unit tangent and first two angular derivatives. -/
structure AngularSlice (γ : ℝ→ℂ) (T : ℝ→ℂ) (v w : ℝ→ℝ) (ρ : ℝ) : Prop where
  radius : 0<ρ
  velocity : ∀ x, deriv γ x=(ρ:ℂ)*T x
  unit : ∀ x, ‖T x‖=1
  turn : ∀ x, HasDerivAt T ((v x:ℂ)*Complex.I*T x) x
  turnDeriv : ∀ x, HasDerivAt v (w x) x

theorem AngularSlice.components {γ T : ℝ→ℂ} {v w : ℝ→ℝ} {ρ : ℝ}
    (h : AngularSlice γ T v w ρ) (x : ℝ) :
    curvature γ x=v x/ρ ∧ curvatureGradient γ x=w x/ρ^2 := by
  have sp (u : ℝ) : speed γ u=ρ := by
    rw [speed,h.velocity,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.radius,h.unit,mul_one]
  have shape (u : ℝ) : curvature γ u=v u/ρ := by
    have units (s : ℝ) : (T s).re^2+(T s).im^2=1 := by
      have e:=Complex.sq_norm (T s)
      rw [h.unit] at e
      simpa [Complex.normSq_apply,pow_two] using e.symm
    simpa [h.unit] using projected_curvature h.radius (0:ℂ) v (by simpa using h.velocity) h.turn
      (fun u=>by simpa using (norm_ne_zero_iff.mp (by rw [h.unit]; norm_num : ‖T u‖≠0))) units u
  refine ⟨shape x,?_⟩
  unfold curvatureGradient arcDerivative
  rw [show curvature γ=(fun u=>v u/ρ) from funext shape,((h.turnDeriv x).div_const ρ).deriv,sp]
  simp only [smul_eq_mul]
  ring

/-- Only spatial angular derivatives need to be continuous in the family
parameters. No negative-time continuation at a launch is required. -/
theorem continuous_components {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    (γ T : Y→ℝ→ℂ) (v w : Y→ℝ→ℝ) (ρ : Y→ℝ)
    (h : ∀ p∈K, AngularSlice (γ p) (T p) (v p) (w p) (ρ p))
    (hr : ContinuousOn ρ K)
    (hv : ContinuousOn (fun z : Y×ℝ=>v z.1 z.2) (K ×ˢ univ))
    (hw : ContinuousOn (fun z : Y×ℝ=>w z.1 z.2) (K ×ˢ univ)) :
    ContinuousOn (fun z : Y×ℝ=>curvature (γ z.1) z.2) (K ×ˢ univ) ∧
    ContinuousOn (fun z : Y×ℝ=>curvatureGradient (γ z.1) z.2) (K ×ˢ univ) := by
  have cr : ContinuousOn (fun z : Y×ℝ=>ρ z.1) (K ×ˢ (univ : Set ℝ)) :=
    hr.comp continuous_fst.continuousOn (fun _ hz=>hz.1)
  exact ⟨(hv.div cr (fun z hz=>(h z.1 hz.1).radius.ne')).congr
      (fun z hz=>((h z.1 hz.1).components z.2).1),
    (hw.div (cr.pow 2) (fun z hz=>pow_ne_zero 2 (h z.1 hz.1).radius.ne')).congr
      (fun z hz=>((h z.1 hz.1).components z.2).2)⟩

/-- A physical tube containing errors in curvature, its arclength derivative
and log radius. The comparison fields may depend on both parameters and phase. -/
def boxError {Y : Type*} (γ : Y→ℝ→ℂ) (ρ ρref : Y→ℝ) (kref wref : Y×ℝ→ℝ)
    (dk dw dl : ℝ) (z : Y×ℝ) : ℝ :=
  max (|curvature (γ z.1) z.2-kref z|/dk)
    (max (|curvatureGradient (γ z.1) z.2-wref z|/dw)
      (|Real.log (ρ z.1)-Real.log (ρref z.1)|/dl))

theorem boxError_continuous {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    (γ T : Y→ℝ→ℂ) (v w : Y→ℝ→ℝ) (ρ ρref : Y→ℝ) (kref wref : Y×ℝ→ℝ)
    (h : ∀ p∈K, AngularSlice (γ p) (T p) (v p) (w p) (ρ p))
    (hr : ContinuousOn ρ K) (href : ContinuousOn ρref K) (pref : ∀p∈K, 0<ρref p)
    (hv : ContinuousOn (fun z : Y×ℝ=>v z.1 z.2) (K ×ˢ univ))
    (hw : ContinuousOn (fun z : Y×ℝ=>w z.1 z.2) (K ×ˢ univ))
    (ck : ContinuousOn kref (K ×ˢ univ)) (cw : ContinuousOn wref (K ×ˢ univ))
    (dk dw dl : ℝ) : ContinuousOn (boxError γ ρ ρref kref wref dk dw dl) (K ×ˢ univ) := by
  obtain ⟨c₀,c₁⟩ := continuous_components γ T v w ρ h hr hv hw
  have c₂ := (hr.log (fun p hp=>(h p hp).radius.ne')).sub
      (href.log (fun p hp=>(pref p hp).ne'))
  exact (((c₀.sub ck).abs).div_const dk).sup
    ((((c₁.sub cw).abs).div_const dw).sup
      (((c₂.abs.div_const dl).comp continuous_fst.continuousOn (fun _ hz=>hz.1))))

end MigrationGeometry.RestartTube
#print axioms MigrationGeometry.RestartTube.boxError_continuous
