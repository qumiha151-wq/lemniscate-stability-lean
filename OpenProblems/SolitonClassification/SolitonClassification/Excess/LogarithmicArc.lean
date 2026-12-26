import SolitonClassification.Excess.CentralTime

/-! # The limiting coefficient on the arc through the maximum and placement within a period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

/-- Size of the correction to L/A. -/
def gauge (p : Profile) := mesh p^2*log p.A

theorem gauge_pos (h : 1<p.A) : 0<gauge p :=
  mul_pos (sq_pos_of_pos (mesh_pos p)) (Real.log_pos h)

theorem mesh_square (p : Profile) : mesh p^2=(p.A^((4:ℝ)/3))⁻¹ := by
  rw [mesh,raise,inv_pow,←Real.rpow_mul_natCast p.Ap.le,
    show (2:ℝ)/3*↑(2:ℕ)=4/3 by norm_num]

theorem gauge_eq (p : Profile) : gauge p=log p.A/p.A^((4:ℝ)/3) := by
  rw [gauge,mesh_square,mul_comm,←div_eq_mul_inv]

theorem physical_gauge (p : Profile) : p.A*gauge p=log p.A/p.A^((1:ℝ)/3) := by
  have r := p.Ap
  have k : p.A^((1:ℝ)/3)*p.A=p.A^((4:ℝ)/3) := by
    rw [←Real.rpow_add_one r.ne',show (1:ℝ)/3+1=4/3 by norm_num]
  rw [gauge_eq,←k]
  field_simp

theorem gauge_zero (i : Tendsto (fun n => (P n).A) atTop atTop) :
    Tendsto (fun n => gauge (P n)) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<4/3)).tendsto_div_nhds_zero.comp i).congr
    (fun n => (gauge_eq _).symm)

theorem physical_zero (i : Tendsto (fun n => (P n).A) atTop atTop) :
    Tendsto (fun n => (P n).A*gauge (P n)) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/3)).tendsto_div_nhds_zero.comp i).congr
    (fun n => (physical_gauge _).symm)

theorem mesh_negligible (i : Tendsto (fun n => (P n).A) atTop atTop) :
    Tendsto (fun n => mesh (P n)^2/gauge (P n)) atTop (𝓝 0) := by
  refine ((Real.tendsto_log_atTop.comp i).inv_tendsto_atTop).congr ?_
  intro n
  have r := mesh_pos (P n)
  simp only [Pi.inv_apply,Function.comp_apply,gauge,div_eq_mul_inv,mul_inv]
  rw [←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem quotient_limit {U V : ℕ → ℝ}
    (i : Tendsto (fun n => (P n).A) atTop atTop) (s : Tendsto V atTop (𝓝 b))
    (e : ∀ᶠ n in atTop, |U n-V n*gauge (P n)|≤C*mesh (P n)^2) :
    Tendsto (fun n => U n/gauge (P n)) atTop (𝓝 b) := by
  have h := (mesh_negligible i).const_mul C
  rw [mul_zero] at h
  refine tendsto_of_sub_tendsto_zero b s ?_
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall (fun n => dist_nonneg)) ?_ h)
  filter_upwards [e,i.eventually (eventually_gt_atTop (1:ℝ))] with n r j
  have u := gauge_pos j
  rw [Real.dist_eq,sub_zero,Pi.sub_apply,show U n/gauge (P n)-V n=
        (U n-V n*gauge (P n))/gauge (P n) by rw [sub_div,mul_div_cancel_right₀ _ u.ne'],
      abs_div,abs_of_pos u,←mul_div_assoc]
  exact div_le_div_of_nonneg_right r u.le

end

/-! ## The full arc fits and has the universal coefficient -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

def logCoefficient := 2*cStar^2/(3*omega0)
theorem coefficient_pos : 0<logCoefficient :=
  div_pos (mul_pos (by norm_num) cStar_sq) (mul_pos (by norm_num) omega0_pos)

theorem restore_length {u : ℕ → ℝ} {c : ℝ} (i : Tendsto (fun n => (P n).A) atTop atTop)
    (s : Tendsto (fun n => (u n-b)/gauge (P n)) atTop (𝓝 c)) :
    Tendsto u atTop (𝓝 b) := by
  have t := (s.mul (gauge_zero i)).add_const b
  rw [mul_zero,zero_add] at t
  refine t.congr' ?_
  filter_upwards [i.eventually (eventually_gt_atTop (1:ℝ))] with n h
  rw [div_mul_cancel₀ _ (gauge_pos h).ne',sub_add_cancel]

structure Critical (P : ℕ → Profile) : Prop where
  high : Tendsto (fun n => (P n).A) atTop atTop
  leading : Tendsto (fun n => (P n).length) atTop (𝓝 minLength)

namespace Critical
variable (f : Critical P)
include f

theorem narrow : ∀ᶠ C in atTop, ∀ᶠ n in atTop, Narrow (P n) C := eventual_narrow f.high f.leading

theorem quantized : Tendsto (fun n => magnitude (P n)) atTop (𝓝 (cStar^2)) :=
  (quantization_A (P:=P) f.high f.leading).2

theorem span_asymptotic (h : ∀ᶠ n in atTop, Narrow (P n) C) :
    Tendsto (fun n => (spanTime (P n) C-2*halfTime)/gauge (P n)) atTop
      (𝓝 logCoefficient) := by
  have k := quotient_limit (C:=24000*C^3) (U:=fun n => omega0*spanTime (P n) C-2)
    f.high (f.quantized.const_mul (2/3)) (h.mono fun _ j => j.span)
  have w := k.div_const omega0
  rw [show 2/3*cStar^2/omega0=logCoefficient by unfold logCoefficient;ring] at w
  refine w.congr (fun n => ?_)
  rw [halfTime]
  have g := omega0_pos
  field_simp

theorem span_leading (h : ∀ᶠ n in atTop, Narrow (P n) C) :
    Tendsto (fun n => spanTime (P n) C) atTop (𝓝 (2*halfTime)) :=
  restore_length f.high (f.span_asymptotic h)

theorem fits (h : ∀ᶠ n in atTop, Narrow (P n) C) :
    ∀ᶠ n in atTop, spanTime (P n) C<(P n).length := by
  have g : 0<minLength-2*halfTime := by unfold minLength;linarith only [D_pos]
  filter_upwards [(f.leading.sub (f.span_leading h)).eventually (lt_mem_nhds g)]
    with n i using sub_pos.mp i

end Critical

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.gauge_zero
#print axioms ClosedSimilarity.Limits.Excess.physical_zero
#print axioms ClosedSimilarity.Limits.Excess.quotient_limit
#print axioms ClosedSimilarity.Limits.Excess.Critical.span_asymptotic
#print axioms ClosedSimilarity.Limits.Excess.Critical.fits
