import Migration.QuarterReferenceTime
import Migration.EquiarclengthTube

/-! Pointwise estimates on the actual curve in its original labels. -/

noncomputable section
open Set
open scoped ComplexConjugate
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes AngleRecovery GeometricRate MaterialGauge RestartTube
set_option maxHeartbeats 1300000

private theorem direction_gap (a b : ℝ) : ‖direction a - direction b‖ ≤ |a-b| := by
  have d (x : ℝ) : HasDerivAt direction ((1:ℂ)*Complex.I*direction x) x := by
    simpa using (direction_rate (hasDerivAt_id' x))
  have u (x : ℝ) : ‖deriv direction x‖ ≤ 1 := by
    rw [(d x).deriv]
    simp [ProjectedAngle.unit_direction]
  simpa only [one_mul,Real.norm_eq_abs] using
    (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (d x).differentiableAt) (fun x _ => u x) (mem_univ b) (mem_univ a)

private theorem in_labels {γ : ℝ → ℂ} (s : ContDiff ℝ 5 γ) (reg : ∀ u, deriv γ u ≠ 0) :
    tangent (γ ∘ label) = tangent γ ∘ label ∧
    curvature (γ ∘ label) = curvature γ ∘ label ∧
    curvatureGradient (γ ∘ label) = curvatureGradient γ ∘ label := by
  have dg := s.differentiable (by decide)
  obtain ⟨_,sl,pl,_⟩ := label_regular
  have dl := sl.differentiable (by simp)
  have d : ContDiff ℝ 4 (deriv γ) := (contDiff_succ_iff_deriv.mp s).2.2
  have sp : ContDiff ℝ 4 (speed γ) := d.norm ℝ reg
  have st : ContDiff ℝ 4 (tangent γ) := (sp.inv (fun x => (speed_pos reg x).ne')).smul d
  have dt : ContDiff ℝ 3 (deriv (tangent γ)) := (contDiff_succ_iff_deriv.mp st).2.2
  have sk : ContDiff ℝ 3 (curvature γ) := (Complex.imCLM.contDiff.comp
    ((Complex.conjCLE.contDiff.comp (st.of_le (by decide))).mul dt)).div
      (sp.of_le (by decide)) (fun u => (speed_pos reg u).ne')
  have T : tangent (γ ∘ label) = tangent γ ∘ label := relabel_arc dg dg dl pl
  have k : curvature (γ ∘ label) = curvature γ ∘ label := by
    funext x
    have a := (((st.differentiable (by decide) (label x)).hasDerivAt).scomp x (dl x).hasDerivAt).deriv
    change deriv (tangent γ ∘ label) x = deriv label x • deriv (tangent γ) (label x) at a
    simp only [Function.comp_apply,curvature,T,a,relabel_speed dg dl pl]
    rw [Complex.real_smul,mul_left_comm _ ((deriv label x:ℝ):ℂ),←Complex.real_smul,
      Complex.smul_im,smul_eq_mul]
    field_simp [(pl x).ne',(speed_pos reg (label x)).ne']
  refine ⟨T,k,?_⟩
  rw [curvatureGradient,k]
  exact relabel_arc dg (sk.differentiable (by decide)) dl pl

variable {z : Spectrum width} {clock : ℝ → ℝ} {X : ℝ → ℝ → ℂ} {A : ℝ → ℝ → ℝ}

theorem PhysicalRun.frame (run : PhysicalRun z clock X A) (t : ℝ)
    (ht : t ∈ Icc 0 (physicalTime z)) (x : ℝ) :
    tangent (X t) (label x) = direction (θ z (clock t) x) ∧
    curvature (X t) (label x) = iteratedDeriv 1 (θ z (clock t)) x / metric z (clock t) ∧
    curvatureGradient (X t) (label x) =
      iteratedDeriv 2 (θ z (clock t)) x / (metric z (clock t))^2 := by
  obtain ⟨_,sm,reg⟩ := run.motion.2.2.2.1 t ht
  obtain ⟨T,k,g⟩ := in_labels sm reg
  obtain ⟨hc,_,d⟩ := run.data t ht
  let f := θ z (clock t)
  let r := metric z (clock t)
  have pos : 0 < r := run.tracked.native.2.2.2.1 _
  have s : ContDiff ℝ 4 f := run.tracked.native.2.2.2.2.1.slice _ hc
  have dx (y : ℝ) : deriv (X t ∘ label) y = (r:ℂ)*direction (f y) := (d y).deriv
  have sl : AngularSlice (X t ∘ label) (fun y => direction (f y))
      (iteratedDeriv 1 f) (iteratedDeriv 2 f) r := by
    refine ⟨pos,dx,fun y => ProjectedAngle.unit_direction _,fun y => direction_rate ?_,?_⟩
    · rw [iteratedDeriv_one]
      exact (s.differentiable (by decide) y).hasDerivAt
    · intro y
      rw [show (2:ℕ) = 1+1 by decide,iteratedDeriv_succ (n:=1)]
      exact (s.differentiable_iteratedDeriv 1 (by decide) y).hasDerivAt
  have a := sl.components x
  rw [k,g] at a
  refine ⟨?_,a⟩
  change (tangent (X t) ∘ label) x = direction (f x)
  have sp : speed (X t ∘ label) x = r := by
    rw [speed,dx,norm_mul,ProjectedAngle.unit_direction,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos pos]
  rw [←T,tangent,arcDerivative,sp,dx,Complex.real_smul,Complex.ofReal_inv]
  exact inv_mul_cancel_left₀ (by exact_mod_cast pos.ne' : (r:ℂ) ≠ 0) _

/-- The comparison uses the actual scale of the physical immersion. -/
structure GeometryBounds (γ : ℝ → ℂ) (r u x : ℝ) : Prop where
  tangent_error : ‖tangent γ (label x) - direction (realArchive u x)‖ < 6/10^9
  curvature_error : |r*curvature γ (label x) - iteratedDeriv 1 (realArchive u) x| < 0.0000123
  gradient_error :
    |r^2*curvatureGradient γ (label x) - iteratedDeriv 2 (realArchive u) x| < 0.0252

theorem PhysicalRun.geometry (run : PhysicalRun z clock X A)
    (t : ℝ) (ht : t ∈ Icc 0 (physicalTime z)) (x : ℝ) :
    GeometryBounds (X t) (metric z (clock t)) (clock t) x := by
  obtain ⟨T,k,g⟩ := run.frame t ht x
  have p := run.tracked.native.2.2.2.1 (clock t)
  have j := run.tracked.jets _ (run.data t ht).1 x
  constructor
  · rw [T]
    exact (direction_gap _ _).trans_lt j.value
  · rw [k,mul_div_cancel₀ _ p.ne']
    exact j.first
  · rw [g,mul_div_cancel₀ _ (pow_ne_zero 2 p.ne')]
    exact j.second

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.PhysicalRun.geometry
