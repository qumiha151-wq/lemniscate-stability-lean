import SolitonClassification.Limits.StressWindow
import SolitonClassification.Limits.LoadDistance
import SolitonClassification.Paired.Supports

/-! # Normal and tangential forces in a third order curvature equation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def ThirdControl (z : Motion) (C : ℝ) :=
  (∃ (G : ℝ → ℝ) (b : ℝ), (∀ t, |G t|≤C) ∧
    ∀ t, HasDerivAt z.F (z.h*z.K t*G t-b) t) ∧
  ∀ s t, s<t → (∀ x∈Icc s t, z.K x=0) → False

namespace Profile
variable (p : Profile)

def tangential (x : ℝ) := p.orbit.G (p.arcAt x)/p.A

theorem tangential_bound (x : ℝ) : |p.tangential x|≤universal := by
  have j := p.load_eq (p.arcAt x)
  rw [Pitch.Orbit.R,p.load_scaled] at j
  have i := p.Ap
  have k : |p.orbit.G (p.arcAt x)|≤p.A*‖p.D*p.slow.Y x‖ := by
    nlinarith [sq_abs (p.orbit.G (p.arcAt x)),sq_nonneg (p.orbit.F (p.arcAt x)),
      show 0≤p.A*‖p.D*p.slow.Y x‖ by positivity]
  rw [tangential,abs_div,abs_of_pos i,div_le_iff₀ i,mul_comm universal]
  apply k.trans
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul p.generator_bound (p.position_bound _)
    (norm_nonneg _) (zero_le_one.trans scale_large)) i.le

theorem scaled_force_d (x : ℝ) :
    HasDerivAt p.slow.F (p.slow.h*p.slow.K x*p.tangential x-p.b) x := by
  have d := ((p.orbit.dF _).comp x (p.arcAt_d x)).div_const p.A
  have e : p.slow.F = fun t => (p.orbit.F ∘ p.arcAt) t/p.A := by
    ext t
    rw [Function.comp_apply,p.orbit_force]
    rfl
  rw [e]
  apply d.congr_deriv
  change (p.c.k (p.arcAt x)*p.orbit.G (p.arcAt x)-p.b)*p.A/p.A=
    p.A^2*(p.c.k (p.arcAt x)/p.A)*(p.orbit.G (p.arcAt x)/p.A)-p.b
  field_simp [p.Ap]
  simp only [mul_div_cancel_right₀ _ p.Ap.ne']

theorem control : ThirdControl p.slow universal := by
  refine ⟨⟨p.tangential,p.b,p.tangential_bound,p.scaled_force_d⟩,?_⟩
  intro s t h k
  have e : p.arcAt s<p.arcAt t :=
    add_lt_add_right (mul_lt_mul_of_pos_left h p.Ap) _
  apply Paired.no_flat (p.c.centeredSupportProfile p.law) p.c.period_pos e
  intro u i
  have q : (u-p.o)/p.A∈Icc s t := by
    rw [mem_Icc,le_div_iff₀ p.Ap,div_le_iff₀ p.Ap]
    simp only [arcAt,mem_Ioo] at i
    constructor <;> linarith
  have r := k _ q
  change p.c.k (p.o+p.A*((u-p.o)/p.A))/p.A=0 at r
  rw [mul_div_cancel₀ _ p.Ap.ne',add_sub_cancel,div_eq_zero_iff,or_iff_left p.Ap.ne'] at r
  exact r

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.control
