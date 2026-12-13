import Migration.LaurentLoadEnvelope

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.Laurent
open PhysicalModes
set_option maxHeartbeats 1000000

open MigrationGeometry.Flow

/-- The normal component of the velocity error of a closed reference.
Z includes the time scaling. D is the primitive of the angular stress. -/
theorem projected_normal_load {γ T : ℝ → ℂ} {ρ : ℝ} (hp : 0 < ρ)
    (g : ℂ) (small : ‖g‖≤1/100) (v w j : ℝ → ℝ)
    (vel : ∀ x,deriv γ x=(ρ:ℂ)*(T x-g)) (unit : ∀x,‖T x‖=1)
    (turn : ∀x, HasDerivAt T ((v x:ℂ)*Complex.I*T x) x)
    (dv : ∀x, HasDerivAt v (w x) x) (dw : ∀x, HasDerivAt w (j x) x)
    {V W J : ℝ} (hv : ∀ x ∈ Icc 0 period, |v x|≤V)
    (hw : ∀ x ∈ Icc 0 period, |w x|≤W) (hj : ∀ x ∈ Icc 0 period, |j x|≤J)
    {D : ℝ → ℂ} (pr : MeanPrimitive (stressInput v w) D)
    {x : ℝ} (hx : x ∈ Icc 0 period)
    (Z : ℂ) {h G : ℝ} (width : 0≤h) (cap : ‖g‖≤G) :
    |inner ℝ Z (normal γ x) + h*(ρ^3*force γ x -
      (j x+(v x)^3/2)*inner ℝ (Complex.I*T x) (normal γ x)
      + ((D x).re - v x*w x)*inner ℝ (T x) (normal γ x))| ≤
      ‖Z‖ + h*G*shapeLoad V W J := by
  have a := shape_load hp g small v w j vel unit turn dv dw hv hw hj pr hx
  have reg (y : ℝ) : deriv γ y ≠ 0 := by
    rw [vel]
    apply mul_ne_zero (by exact_mod_cast hp.ne')
    intro e
    have t := unit y
    rw [sub_eq_zero.mp e] at t
    linarith
  have p := abs_real_inner_le_norm Z (normal γ x)
  rw [normal_unit reg,mul_one] at p
  have nv := (abs_nonneg _).trans (hv x hx)
  have nw := (abs_nonneg _).trans (hw x hx)
  have nj := (abs_nonneg _).trans (hj x hx)
  have sn : 0 ≤ shapeLoad V W J := by unfold shapeLoad; positivity
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg width,mul_assoc h]
  exact add_le_add p (mul_le_mul_of_nonneg_left
    (a.trans (mul_le_mul_of_nonneg_right cap sn)) width)

/-- One angular RMS test supplies the full-slab load and the stronger
pointwise-in-time input used near the integrable smoothing singularity.
B bounds conversion to the physical norm, C bounds the scaled geometric term. -/
theorem elastic_slab_estimate {θ q : Series} {K : ℤ} (h : ℝ) (hk : 0≤K)
    (a : Box 16 K θ) (b : Box 16 K q) (c : CosinePath θ) (d : CosinePath q)
    {A B C : ℝ} (pos : 0<A) (hB : 0≤B) (hC : 0≤C)
    (rms : (∫ t in (-1:ℝ)..1, timeEnergy (elasticResidual h θ q) t)/2 ≤ A^2) :
    let p := elasticResidual h θ q
    ∃ E : ℝ → ℝ, Continuous E ∧ (∀ t, 0≤E t) ∧
      (∫ t in (-1:ℝ)..1, E t)/2 ≤ A ∧
      (∫ t in (-1:ℝ)..1, B*(E t+C))/2 ≤ B*(A+C) ∧
      (∀ t, B*(E t+C) ≤ B*(195*A+C)) ∧
      ∀ (t : ℝ) (N : ℝ → ℂ), Continuous N → (∀ x, ‖N x‖=1) →
        let f := fun x => N x * value p (Real.arccos t) x
        let Z := centeredIntegral f
        MeanPrimitive f Z ∧ ‖coeff f 0‖ ≤ E t ∧
        (∫ x in (0:ℝ)..period, (‖Z x‖+C)^2) ≤ period*(E t+C)^2 := by
  obtain ⟨ch,avg,sup,both⟩ := split_load h hk a b c d pos rms
  obtain ⟨avg',sup'⟩ := weighted_load (c:=C) hB avg (fun t => (sup t).2)
  refine ⟨_,ch,fun t => (sup t).1,avg,avg',sup',?_⟩
  intro t N cn un
  obtain ⟨pr,mean,prim⟩ := both t N cn un
  exact ⟨pr,mean,load_envelope pr.cont (sup t).1 hC (Real.sqrt_le_iff.mp prim).2⟩

end MigrationGeometry.RestartDuhamel.Laurent
#print axioms MigrationGeometry.RestartDuhamel.Laurent.projected_normal_load
#print axioms MigrationGeometry.RestartDuhamel.Laurent.elastic_slab_estimate
