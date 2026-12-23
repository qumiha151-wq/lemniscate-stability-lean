import Migration.Carrier.Flattening.HalfLineEnvelope

/-! # Centering and the inverse of spatial differentiation on zero-mean data -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Flattening
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  Frequency AffineCell
variable {r t P D a b x y s : ℝ} {f : ℝ → ℝ} {θ ψ u v : ℝ → ℝ → ℝ}
  {j k : ℕ} {n : ℤ} {M L : ℤ → ℝ}

def center (f : ℝ → ℝ) (x : ℝ) := f x - AngleRecovery.average f
def anti (f : ℝ → ℝ) (x : ℝ) := ∫ y in (0:ℝ)..x, center f y

theorem center_d (f : ℝ → ℝ) : deriv (center f) = deriv f := by
  funext x
  exact deriv_sub_const _

theorem center_smooth (c : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (center f) :=
  c.sub contDiff_const

theorem center_cycle (p : Function.Periodic f period) :
    Function.Periodic (center f) period :=
  fun _ => congrArg (· - _) (p _)

theorem center_zero (c : Continuous f) : (∫ x in (0:ℝ)..period, center f x) = 0 := by
  unfold center
  rw [intervalIntegral.integral_sub (c.intervalIntegrable ..)
    (continuous_const.intervalIntegrable ..),intervalIntegral.integral_const,sub_zero,
    smul_eq_mul,AngleRecovery.average,mul_div_cancel₀ _ PhysicalModes.period_pos.ne',sub_self]

theorem zero_amp (c : Continuous f) : amp (center f) 0 = 0 := by
  simp only [amp,cf,avg,Frequency.mode,Int.cast_zero,zero_add,tone_zero,map_one,one_mul,
    liftR,intervalIntegral.integral_ofReal,center_zero c,Complex.ofReal_zero,mul_zero,norm_zero]

theorem anti_d (c : Continuous f) (x : ℝ) : HasDerivAt (anti f) (center f x) x :=
  ((c.sub continuous_const).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem anti_smooth (c : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (anti f) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (anti_d c.continuous x).differentiableAt,?_⟩
  rw [show deriv (anti f) = center f from funext fun x => (anti_d c.continuous x).deriv]
  exact center_smooth c

theorem anti_cycle (c : Continuous f) (p : Function.Periodic f period) :
    Function.Periodic (anti f) period := by
  have q : Continuous (center f) := c.sub continuous_const
  intro x
  have w := (center_cycle p).intervalIntegral_add_eq x 0
  rw [zero_add,center_zero c] at w
  rw [anti,← intervalIntegral.integral_add_adjacent_intervals
    (q.intervalIntegrable 0 x) (q.intervalIntegrable x _),w,add_zero]
  rfl

theorem away (i : n ≠ 0) : 1 ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs i

theorem center_le (c : ContDiff ℝ ∞ f) (p : Function.Periodic f period) (n : ℤ) :
    amp (center f) n ≤ amp f n := by
  by_cases q : n = 0
  · rw [q,zero_amp c.continuous]; exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le (away q))
  rw [← amp_d (center_smooth c) (center_cycle p),center_d,amp_d c p]

theorem prim_le (c : ContDiff ℝ ∞ f) (p : Function.Periodic f period) (n : ℤ) :
    amp (center (anti f)) n ≤ amp f n := by
  have b := anti_smooth c
  have a := anti_cycle c.continuous p
  by_cases q : n = 0
  · rw [q,zero_amp b.continuous]; exact norm_nonneg _
  apply le_trans (center_le b a n)
  apply le_trans (le_mul_of_one_le_left (norm_nonneg _) (away q))
  change |(n:ℝ)| * amp (anti f) n ≤ _
  rw [← amp_d b a,show deriv (anti f) = center f from
    funext fun x => (anti_d c.continuous x).deriv]
  exact center_le c p n

namespace Envelope
variable (h : Envelope u)
include h

theorem scale (r : ℝ) : Envelope (fun t x => r * u t x) := by
  obtain ⟨M,l,d⟩ := h.bound
  refine ⟨fun t => contDiff_const.mul (h.smooth t),
    fun t x => congrArg (r*·) (h.cycle t x),_,l.mul_left ‖(r:ℂ)‖,fun t i n => ?_⟩
  rw [amp,show liftR (fun x => r * u t x) = fun x => (r:ℂ) * liftR (u t) x from
    funext fun x => Complex.ofReal_mul ..,cf_const_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (d t i n) (norm_nonneg _)

theorem recenter : Envelope (fun t => center (u t)) := by
  obtain ⟨M,l,d⟩ := h.bound
  exact ⟨fun t => center_smooth (h.smooth t),fun t => center_cycle (h.cycle t),M,l,
    fun t i n => (center_le (h.smooth t) (h.cycle t) n).trans (d t i n)⟩

theorem primitive : Envelope (fun t => center (anti (u t))) := by
  obtain ⟨M,l,d⟩ := h.bound
  exact ⟨fun t => center_smooth (anti_smooth (h.smooth t)),
    fun t => center_cycle (anti_cycle (h.smooth t).continuous (h.cycle t)),M,l,
    fun t i n => (prim_le (h.smooth t) (h.cycle t) n).trans (d t i n)⟩

end Envelope

end Flattening

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Flattening.prim_le
#print axioms MigrationGeometry.Carrier.Flattening.Envelope.primitive
