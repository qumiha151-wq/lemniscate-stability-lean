import LengthGrowth.Winding.OuterLevel
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Complex LengthGrowth.RotatingFront
variable {a : Profile} {K : ℝ → ℝ} {P : ℝ → ℂ} {C s : ℝ}

theorem spin_add (x y : ℝ) : spin (x+y) = spin x * spin y := by
  rw [spin,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

theorem phase_shift (K : ℝ → ℝ) (P : ℝ → ℂ) (q t : ℝ) :
    profile K P q t = spin q * profile K P 0 t := by
  simp only [profile,spin_add q,zero_add,mul_assoc]

theorem spin_period : Function.Periodic spin (2*Real.pi) := by
  intro x
  unfold spin
  push_cast
  rw [add_mul,Complex.exp_periodic]

theorem aligned (K : ℝ → ℝ) (P : ℝ → ℂ) (s : ℝ) :
    ∃ q : ℝ, (profile K P q s).re = ‖P s‖ := by
  let z := profile K P 0 s
  have hz : (‖z‖:ℂ)*spin z.arg = z := Complex.norm_mul_exp_arg_mul_I _
  have h : spin (-z.arg)*z = (‖z‖:ℂ) := by
    calc
      _ = spin (-z.arg)*((‖z‖:ℂ)*spin z.arg) := by rw [hz]
      _ = (‖z‖:ℂ)*(spin (-z.arg)*spin z.arg) := by ring
      _ = _ := by rw [← spin_add,neg_add_cancel]; simp [spin]
  refine ⟨-z.arg,?_⟩
  rw [phase_shift,h,Complex.ofReal_re]
  exact profile_norm K P 0 s

theorem slope_id {z : ℂ} {b : ℝ} (hz : 0 < ‖z‖)
    (he : (spin (Real.arctan b) * z).im = 0) : -z.im / z.re = b := by
  let q := Real.arctan b
  have h : Real.cos q * z.im + Real.sin q * z.re = 0 := by
    simpa only [spin,Complex.mul_im,exp_ofReal_mul_I_re,exp_ofReal_mul_I_im] using he
  have hc : 0 < Real.cos q := Real.cos_arctan_pos b
  have e : Real.sin q = b * Real.cos q :=
    (div_eq_iff hc.ne').mp ((Real.tan_eq_sin_div_cos q).symm.trans (Real.tan_arctan b))
  rw [e] at h
  have d : z.im + b*z.re = 0 := by
    apply (mul_eq_zero.mp (show Real.cos q * (z.im+b*z.re) = 0 by linarith only [h])).resolve_left hc.ne'
  have hn : z.re ≠ 0 := by
    intro u
    rw [u,mul_zero,add_zero] at d
    have e : z = 0 := Complex.ext u d
    exact (norm_pos_iff.mp hz) e
  exact (div_eq_iff hn).mpr (by linarith only [d])

theorem unaligned (ha : Matching.Front a) (r : RoundEnd a.k (body a) C)
    (hs : Peak (body a) s) :
    ∃ q : ℝ, ∀ t : ℝ, 0 ≤ t → |(profile a.k (body a) q t).re| < ‖body a s‖ := by
  let p := profile a.k (body a) 0
  obtain ⟨b,hb⟩ := ((finite_outer ha r (by linarith only [hs.above] :
    1 < ‖body a s‖)).image (fun t => -(p t).im/(p t).re)).exists_notMem
  refine ⟨Real.arctan b,fun t ht => ?_⟩
  let z := profile a.k (body a) (Real.arctan b) t
  have he : ‖z‖ = ‖body a t‖ := profile_norm _ _ _ _
  by_contra! hn
  have u := hs.greatest t ht
  have hl : ‖body a t‖ = ‖body a s‖ := le_antisymm u
    (hn.trans ((abs_re_le_norm z).trans he.le))
  have eq : |z.re| = ‖z‖ := le_antisymm (abs_re_le_norm z) ((he.le.trans u).trans hn)
  have im : z.im = 0 := by
    have j := congrArg (fun x : ℝ => x^2) eq
    simp only [sq_abs,← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at j
    nlinarith only [j]
  have hp : 0 < ‖p t‖ := by rw [show ‖p t‖ = ‖body a t‖ from profile_norm _ _ _ _,hl]; linarith [hs.above]
  exact hb ⟨t,⟨ht,hl⟩,slope_id hp (by rw [← phase_shift]; exact im)⟩

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.aligned
#print axioms LengthGrowth.Winding.slope_id
#print axioms LengthGrowth.Winding.unaligned
