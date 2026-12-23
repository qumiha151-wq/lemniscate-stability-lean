import Migration.Carrier.Flattening.UniformJets
import Migration.Carrier.AffineCell.PhysicalAngle

/-! # Exponential decay of every derivative of the relative angle -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Flattening

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  AffineCell Smoothing
variable {r t P D a b x y s : ℝ} {f : ℝ → ℝ} {θ ψ u v : ℝ → ℝ → ℝ}
  {j k : ℕ} {n : ℤ} {M L : ℤ → ℝ}

variable (A : Run P)

theorem native (i : 0 ≤ t) : 0 ≤ A.time t ∧ runTime A.r A.θ (A.time t) = t :=
  inverse_after A.valid A.basin i

theorem first_energy (d : Cap P A.r D (A.θ 0)) (i : 0 ≤ t) :
    jetEn 1 (A.angle t) ≤ jetBound P A.r D (A.θ 0) * exp (-Slice.decay P D * t) := by
  obtain ⟨w,l⟩ := native A i
  have m : A.time t ∈ Icc 0 (A.time t) := ⟨w,le_rfl⟩
  have f := d.exp_bound (A.valid _) m
  rw [l] at f
  apply le_trans ((div_le_iff₀ (A.pos t)).mp f)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_trans
    (mul_le_mul_of_nonneg_left (d.scale (A.valid _) m).2
      (div_nonneg (jetEn_nonneg _ _) d.radius.le))
    (le_max_right ..)) (exp_pos _).le

theorem bounded_energy (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ t ≥ 0, jetEn (j+1) (A.angle t) ≤ C := by
  obtain ⟨C,b,h⟩ := spatial_bounds A.valid A.basin j
  have p := PhysicalModes.period_pos
  refine ⟨period*C^2,by positivity,fun t i => ?_⟩
  have c := smooth_jet (A.regular t) (j+1)
  have w (x : ℝ) (_ : x ∈ Icc (0:ℝ) period) : (iteratedDeriv (j+1) (A.angle t) x)^2 ≤ C^2 :=
    sq_le_sq.mpr ((h _ (native A i).1 x).trans (le_abs_self _))
  have y := intervalIntegral.integral_mono_on (μ:=volume) p.le ((c.pow 2).intervalIntegrable ..)
    (continuous_const.intervalIntegrable ..) w
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at y
  exact y

theorem exp_root (b : 0 ≤ a) (w : x^2 ≤ a * exp (-r*t)) :
    x ≤ √a * exp (-(r/2)*t) := by
  rw [show -(r/2)*t = (-r*t)/2 by ring, Real.exp_half,← Real.sqrt_mul b]
  exact Real.le_sqrt_of_sq_le w

/-- The decay exponent may depend on the spatial order. -/
theorem energy_decay (j : ℕ) :
    ∃ C ≥ 0, ∃ r > 0, ∀ t ≥ 0, jetEn (j+1) (A.angle t) ≤ C * exp (-r*t) := by
  induction j with
  | zero =>
    obtain ⟨D,d⟩ := A.basin.cap
    exact ⟨_,zero_le_one.trans (le_max_left ..),_,Slice.decay_pos d.pos d.range,
      fun _ => first_energy A d⟩
  | succ j ih =>
    obtain ⟨C,b,r,h,v⟩ := ih
    obtain ⟨K,k,m⟩ := bounded_energy A (j+2)
    refine ⟨√(C*K),sqrt_nonneg _,r/2,by positivity,fun t i => ?_⟩
    apply exp_root (mul_nonneg b k)
    apply (jet_interpolation (A.regular t) (A.cycle t) (j+1)).trans
    rw [mul_right_comm C]
    exact mul_le_mul (v t i) (m t i) (jetEn_nonneg ..) (by positivity)

end

/-! ## Exponential decay after subtracting the angle at one fixed point -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  AffineCell Smoothing
variable {r t P D a b x y s : ℝ} {f : ℝ → ℝ} {θ ψ u v : ℝ → ℝ → ℝ}
  {j k : ℕ} {n : ℤ} {M L : ℤ → ℝ}

variable (A : Run P)

def pin (f : ℝ → ℝ) (x : ℝ) := f x - f 0

theorem pin_d (f : ℝ → ℝ) : deriv (pin f) = deriv f := funext fun _ => deriv_sub_const _

theorem pin_jet (f : ℝ → ℝ) (j : ℕ) :
    iteratedDeriv (j+1) (pin f) = iteratedDeriv (j+1) f := by
  rw [iteratedDeriv_succ',pin_d,← iteratedDeriv_succ']

theorem shift_to_cell (p : Function.Periodic f period) (x : ℝ) :
    ∃ z ∈ cell, f x = f z := by
  obtain ⟨z,r,l⟩ := p.exists_mem_Ico PhysicalModes.period_pos x 0
  rw [zero_add] at r
  exact ⟨z,Ico_subset_Icc_self r,l⟩

theorem oscillation (c : ContDiff ℝ ∞ f) (p : Function.Periodic f period)
    (j : ℕ) (x y : ℝ) :
    (iteratedDeriv j f x - iteratedDeriv j f y)^2 ≤ period * jetEn (j+1) f := by
  let F := iteratedDeriv j f
  let G := iteratedDeriv (j+1) f
  have m := periodic_jet p j
  have d := diff_jet c j
  have a := smooth_jet c (j+1)
  have v : |F x - F y| ≤ area period G := by
    obtain ⟨u,b,r⟩ := shift_to_cell m x
    obtain ⟨w,e,l⟩ := shift_to_cell m y
    change |iteratedDeriv j f x - iteratedDeriv j f y| ≤ _
    rw [r,l,abs_le]
    constructor <;> linarith [both_traversals m d a b e,both_traversals m d a e b]
  have z := Flow.interval_integral_mul_sq_le (continuous_const (y:=(1:ℝ))) a.abs
    PhysicalModes.period_pos.le
  simp only [one_mul,one_pow,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    mul_one,sq_abs] at z
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) v 2).trans z

theorem pinned_bound (c : ContDiff ℝ ∞ f) (p : Function.Periodic f period)
    (j : ℕ) (x : ℝ) : (iteratedDeriv j (pin f) x)^2 ≤ period * jetEn (j+1) f := by
  cases j with
  | zero => simpa only [iteratedDeriv_zero,pin] using oscillation c p 0 x 0
  | succ j =>
    obtain ⟨z,_,w⟩ := exists_hasDerivAt_eq_zero PhysicalModes.period_pos
      (smooth_jet c j).continuousOn (jet_edge p j).symm (fun y _ => diff_jet c j y)
    rw [pin_jet]
    simpa only [w,sub_zero] using oscillation c p (j+1) x z

/-- Exponential control of the full profile relative to its value at the origin.
In particular the estimate at order zero does not refer to an angle branch. -/
theorem pinned_decay (j : ℕ) :
    ∃ C ≥ 0, ∃ r > 0, ∀ t ≥ 0, ∀ x, ‖iteratedDeriv j (pin (A.angle t)) x‖ ≤
      C * exp (-r*t) := by
  obtain ⟨C,b,r,h,e⟩ := energy_decay A j
  have p := PhysicalModes.period_pos
  refine ⟨√(period*C),sqrt_nonneg _,r/2,by positivity,fun t i x => ?_⟩
  apply exp_root (mul_nonneg p.le b)
  rw [Real.norm_eq_abs,sq_abs,mul_assoc]
  exact (pinned_bound (A.regular t) (A.cycle t) j x).trans
    (mul_le_mul_of_nonneg_left (e t i) p.le)

end

end Flattening

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Flattening.energy_decay
#print axioms MigrationGeometry.Carrier.Flattening.oscillation
#print axioms MigrationGeometry.Carrier.Flattening.pinned_decay
