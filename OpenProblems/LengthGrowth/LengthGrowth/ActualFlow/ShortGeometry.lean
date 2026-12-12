import LengthGrowth.ActualFlow.ShortPhysical
import LengthGrowth.ActualFlow.ShortCircleEnds
import LengthGrowth.ActualFlow.ShortSmooth
noncomputable section
open scoped ComplexConjugate ContDiff
open FreeElasticScalar
namespace LengthGrowth.RotatingFront
open ActualFlow

namespace Profile
variable (a : Profile)

theorem turning_smooth (t : ℝ) : ContDiff ℝ ∞ (a.turning t) :=
  contDiff_const.mul a.place_smooth

theorem chart_smooth (t s : ℝ) (ht : 0 ≤ t) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => a.turning p.1 p.2) (t,s) := by
  have hp : 0 < 1+2*t := by positivity
  have hq := Real.sqrt_pos.mpr hp
  have hr : ContDiffAt ℝ ∞ (fun t : ℝ => 1+2*t) t := by fun_prop
  have h₁ : ContDiffAt ℝ ∞ dilation t := (hr.sqrt hp.ne').sqrt hq.ne'
  have h₂ : ContDiffAt ℝ ∞ clock t := (hr.log hp.ne').div_const 2
  have h₃ : ContDiffAt ℝ ∞ a.spin t := by
    have u : ContDiffAt ℝ ∞ (fun z => ((-a.w * clock z : ℝ):ℂ)) t :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp t (contDiffAt_const.mul h₂)
    exact (u.mul contDiffAt_const).cexp
  have h₄ : ContDiffAt ℝ ∞ a.factor t := by
    have u : ContDiffAt ℝ ∞ (fun z => (dilation z : ℂ)) t :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp t h₁
    exact u.mul h₃
  exact (h₄.comp (t,s) contDiffAt_fst).mul (a.place_smooth.contDiffAt.comp (t,s) contDiffAt_snd)

theorem turning_dist (t s : ℝ) : ‖a.turning t s‖ = dilation t * ‖a.place s‖ := by
  rw [turning,factor,norm_mul,norm_mul,a.spin_norm,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ dilation t from fourthRoot_nonneg _),mul_one]

theorem no_period (h : Matching.Front a) {t : ℝ} (ht : 0 ≤ t) {L : ℝ} (hl : 0 < L) :
    ¬Function.Periodic (a.turning t) L := by
  intro per
  obtain ⟨n,hn⟩ := exists_nat_gt (112/L)
  have far := (div_lt_iff₀ hl).mp hn
  have e := congrArg (fun z : ℂ => ‖z‖) (per.nat_mul_eq n)
  rw [a.turning_dist,a.turning_dist,a.place_zero h,norm_zero,mul_zero] at e
  have hz := (mul_eq_zero.mp e).resolve_left (dilation_pos ht).ne'
  have b := a.circle_radial h far.le
  rw [hz,zero_sub,abs_neg,abs_one] at b
  have u : Real.exp (-((n:ℝ)*L-112)/8) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [far])
  linarith only [b,u]

end Profile

end LengthGrowth.RotatingFront

#print axioms LengthGrowth.RotatingFront.Profile.no_period
