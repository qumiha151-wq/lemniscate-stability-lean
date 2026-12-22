import Migration.Carrier.Junction.NormalPassages

/-! # An exact two-slice identity for the speed and the derivative of its averaged tangent -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace ArcGauge

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open intervalIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {W : ℝ → ℝ → E} {f g : ℝ → E}

/-- A continuous divided difference, defined on the diagonal without division. -/
def average (W : ℝ → ℝ → E) (t s x : ℝ) :=
  ∫ u in (0:ℝ)..1, W ((s-t)*u+t) x

omit [CompleteSpace E] in
theorem average_cont (m : Continuous (Function.uncurry W)) (t : ℝ) :
    Continuous (Function.uncurry (average W t)) := by
  have q : Continuous (fun p : (ℝ × ℝ) × ℝ => ((p.1.1-t)*p.2+t,p.1.2)) := by fun_prop
  exact continuous_parametric_intervalIntegral_of_continuous
    (f:=fun p : ℝ × ℝ => fun u => W ((p.1-t)*u+t) p.2) (m.comp q) continuous_const

theorem average_self (W : ℝ → ℝ → E) (t x : ℝ) : average W t t x = W t x := by
  simp [average,intervalIntegral.integral_const]

omit [CompleteSpace E] in
theorem average_exact (W : ℝ → ℝ → E) (t s x : ℝ) :
    (s-t) • average W t s x = ∫ v in t..s, W v x := by
  rw [average,smul_integral_comp_mul_add (fun v => W v x)]
  simp

theorem time_increment (h : ContinuousOn f (Icc a b)) (m : Continuous g)
    (v : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t) (u : t ∈ Icc a b) (w : s ∈ Icc a b) :
    (∫ x in t..s, g x) = f s - f t := by
  have k (r) (p : r ∈ Icc a b) : (∫ x in a..r, g x) = f r - f a :=
    integral_eq_sub_of_hasDerivAt_of_le p.1 (h.mono (Icc_subset_Icc le_rfl p.2))
      (fun _ q => v _ (Ioo_subset_Ioo le_rfl p.2 q)) (m.intervalIntegrable _ _)
  have e := integral_add_adjacent_intervals (m.intervalIntegrable (μ:=volume) a t)
    (m.intervalIntegrable t s)
  rw [k _ u,k _ w] at e
  exact add_left_cancel (e.trans (by abel))

theorem position_change (d : Immersion a b X) (v : FaceVelocity a b κ X V)
    (u : t ∈ Icc a b) (w : s ∈ Icc a b) (x : ℝ) :
    X s x - X t x = (s-t) • average V t s x := by
  rw [average_exact]
  exact (time_increment (d.time_continuous x)
    (v.cont.comp (continuous_id.prodMk (continuous_const (y:=x))))
    (fun _ z => (v.time _ (Ioo_subset_Icc_self z) x).hasDerivAt (Icc_mem_nhds z.1 z.2))
    u w).symm

end

/-! ## An exact first variation identity for two slopes without differentiating velocity in space -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

def speedX (γ : ℝ → ℂ) (x : ℝ) := (logSlope (deriv γ) x).re * Flow.speed γ x

def meanAxis (γ η : ℝ → ℂ) (x : ℝ) :=
  (Flow.speed γ x + Flow.speed η x)⁻¹ • (deriv γ x + deriv η x)

def axisSlope (γ η : ℝ → ℂ) (x : ℝ) :=
  let s := Flow.speed γ x + Flow.speed η x
  s⁻¹ • (deriv (deriv γ) x + deriv (deriv η) x) +
    (-(speedX γ x + speedX η x) / s^2) • (deriv γ x + deriv η x)

theorem meanAxis_diff (h : deriv γ x ≠ 0) :
    inner ℝ (meanAxis γ η x) (deriv γ x - deriv η x) =
      Flow.speed γ x - Flow.speed η x := by
  have n : 0 < ‖deriv γ x‖ + ‖deriv η x‖ := add_pos_of_pos_of_nonneg
    (norm_pos_iff.mpr h) (norm_nonneg _)
  rw [meanAxis,real_inner_smul_left,inner_sub_right,inner_add_left,inner_add_left,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    real_inner_comm (deriv η x) (deriv γ x),Flow.speed,Flow.speed]
  field_simp
  ring

theorem meanAxis_self (γ : ℝ → ℂ) : meanAxis γ γ = Flow.tangent γ := by
  funext x
  rw [meanAxis,← two_mul,← two_smul ℝ,mul_inv_rev,smul_smul,mul_assoc,
    inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),mul_one]
  rfl

theorem meanAxis_deriv (d : DifferentiableAt ℝ (deriv γ) x) (h : deriv γ x ≠ 0)
    (e : DifferentiableAt ℝ (deriv η) x) (k : deriv η x ≠ 0) :
    HasDerivAt (meanAxis γ η) (axisSlope γ η x) x :=
  (((speed_rate d h).add (speed_rate e k)).inv
    (add_pos (norm_pos_iff.mpr h) (norm_pos_iff.mpr k)).ne').smul
    (d.hasDerivAt.add e.hasDerivAt)

theorem tangent_deriv (d : DifferentiableAt ℝ (deriv γ) x) (h : deriv γ x ≠ 0) :
    HasDerivAt (Flow.tangent γ)
      ((Flow.curvature γ x * Flow.speed γ x) • Flow.normal γ x) x := by
  apply (tangent_rate d h).congr_deriv
  rw [Modulation.curvature d h,div_mul_cancel₀ _ (show Flow.speed γ x ≠ 0 from norm_ne_zero_iff.mpr h),
    Flow.normal,Complex.real_smul,← mul_assoc]
  exact congrArg (fun z => z * Flow.tangent γ x)
    (sub_eq_iff_eq_add'.mpr (Complex.re_add_im _).symm)

theorem axisSlope_self (d : DifferentiableAt ℝ (deriv γ) x) (h : deriv γ x ≠ 0) :
    axisSlope γ γ x = (Flow.curvature γ x * Flow.speed γ x) • Flow.normal γ x := by
  have p := meanAxis_deriv d h d h
  rw [meanAxis_self] at p
  exact p.unique (tangent_deriv d h)

end

/-! ## Joint continuity of the two-slice secant field and its derivative -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

def family {E : Type} (a b : ℝ) (g : ℝ → ℝ → E) (y : Cylinder a b) := g y.1 y.2

theorem slope_cont (d : Immersion a b X) :
    Continuous (family a b (fun t => deriv (X t))) :=
  (SpatialTrace.derivatives d.spatial).1

theorem second_cont (d : Immersion a b X) :
    Continuous (family a b (fun t => deriv (deriv (X t)))) :=
  (SpatialTrace.derivatives d.spatial).2.1

theorem speed_cont (d : Immersion a b X) :
    Continuous (family a b (fun t => Flow.speed (X t))) :=
  (slope_cont d).norm

theorem speed_pos (d : Immersion a b X) (q : Cylinder a b) :
    0 < Flow.speed (X q.1) q.2 := norm_pos_iff.mpr (d.speed _ q.1.property _)

theorem speedX_cont (d : Immersion a b X) :
    Continuous (family a b (fun t => speedX (X t))) :=
  (Complex.continuous_re.comp ((second_cont d).div (slope_cont d)
    (fun p => d.speed _ p.1.property _))).mul (speed_cont d)

theorem frozen (d : Immersion a b X) (p : t ∈ Icc a b) :
    Immersion a b (fun _ => X t) :=
  ⟨Junction.fixed_trace a b (d.space p),fun _ _ => d.closed _ p,fun _ _ => d.speed _ p⟩

theorem meanAxis_cont (d : Immersion a b X) (e : Immersion a b Y) :
    Continuous (family a b (fun t => meanAxis (X t) (Y t))) :=
  (((speed_cont d).add (speed_cont e)).inv₀ (fun p =>
    (add_pos (speed_pos d p) (speed_pos e p)).ne')).smul ((slope_cont d).add (slope_cont e))

theorem axisSlope_cont (d : Immersion a b X) (e : Immersion a b Y) :
    Continuous (family a b (fun t => axisSlope (X t) (Y t))) := by
  have c := (speed_cont d).add (speed_cont e)
  have k (p) := (add_pos (speed_pos d p) (speed_pos e p)).ne'
  have u := (speedX_cont d).add (speedX_cont e)
  exact ((c.inv₀ k).smul ((second_cont d).add (second_cont e))).add
    ((u.neg.div (c.pow 2) (fun p => pow_ne_zero _ (k p))).smul ((slope_cont d).add (slope_cont e)))

theorem at_slice {E : Type} [TopologicalSpace E] {f : ℝ → ℝ → E}
    (m : Continuous (family a b f)) (h : t ∈ Icc a b) : Continuous (f t) :=
  m.comp ((continuous_const (y:=(⟨t,h⟩ : Icc a b))).prodMk continuous_id)

theorem curve_d (d : Immersion a b X) (h : t ∈ Icc a b) :
    Differentiable ℝ (X t) := (d.space h).differentiable (by decide)

theorem slope_d (d : Immersion a b X) (h : t ∈ Icc a b) :
    Differentiable ℝ (deriv (X t)) :=
  (Fourth.lower (d.space h) : ContDiff ℝ 4 (deriv (X t))).differentiable (by decide)

end

end ArcGauge

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.ArcGauge.position_change
#print axioms MigrationGeometry.Carrier.ArcGauge.meanAxis_diff
#print axioms MigrationGeometry.Carrier.ArcGauge.axisSlope_self
#print axioms MigrationGeometry.Carrier.ArcGauge.axisSlope_cont
