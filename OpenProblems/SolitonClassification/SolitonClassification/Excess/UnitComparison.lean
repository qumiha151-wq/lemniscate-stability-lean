import SolitonClassification.Excess.RadialEstimate
import SolitonClassification.Spiral.RotatingExpanders

/-! # Stability of the logarithmic quotient under generator normalization -/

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

open Spiral
variable {σ τ : ℝ}

theorem length_change (g : p.a=1) (i : σ^2=1) :
    |(unitProfile p i).length-p.length|≤p.length*p.b^2 := by
  let t := (unitScale p i).t
  have u : 0<t := (unitScale p i).pos
  let v := (t^2)⁻¹
  have e : v^4=1+p.b^2 := by
    rw [show v^4=(t^8)⁻¹ by unfold v;rw [inv_pow,←pow_mul]]
    rw [show t^8=(rateSize p)⁻¹ from eighth p i,inv_inv,rateSize,g,one_pow]
  have r : 0<v := by unfold v;positivity
  have j : 1≤v := le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) r.le
    (by rw [e,one_pow];exact le_add_of_nonneg_right (sq_nonneg _))
  have k : v≤v^4 := by simpa only [pow_one] using pow_le_pow_right₀ j (by decide : 1≤4)
  have a : (unitProfile p i).length=p.length*v := by
    rw [unitProfile,Scale.length,div_eq_mul_inv]
  rw [a,←mul_sub_one,abs_mul,abs_of_pos p.length_pos,abs_of_nonneg (sub_nonneg.mpr j)]
  exact mul_le_mul_of_nonneg_left (by linarith only [e,k]) p.length_pos.le

theorem gauge_change (i : 1<p.A) (e : σ^2=1) :
    let t := (unitScale p e).t
    gauge (unitProfile p e)/gauge p=(log t/log p.A+1)/t^((4:ℝ)/3) := by
  have g := (unitScale p e).pos
  have a := p.Ap
  have l := Real.log_pos i
  dsimp only
  rw [gauge_eq,gauge_eq,unitProfile,Scale.amplitude,Real.log_mul g.ne' a.ne',
    Real.mul_rpow g.le a.le]
  field_simp

end

/-! ## The logarithmic coefficient is invariant under unit normalization -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

open Spiral
variable {σ τ : ℝ}

namespace Normalize

variable (l : LimitsAtInfinity C P) (dil : ∀ i, (P i).a=1) (e : σ^2=1)
include l dil

theorem denominator :
    Tendsto (fun n => gauge (units P e n)/gauge (P n)) atTop (𝓝 1) := by
  have v := l.factors dil e
  have m := (v.log one_ne_zero).div_atTop (Real.tendsto_log_atTop.comp l.amplitude)
  have k := (m.add_const 1).div (v.rpow_const (p:=(4:ℝ)/3) (Or.inl one_ne_zero))
    (by rw [Real.one_rpow];exact one_ne_zero)
  rw [zero_add,Real.one_rpow,div_one] at k
  refine k.congr' ?_
  filter_upwards [l.amplitude.eventually (eventually_gt_atTop (1:ℝ))] with n i
  exact (gauge_change i e).symm

theorem numerator :
    Tendsto (fun n => ((units P e n).length-(P n).length)/gauge (P n)) atTop (𝓝 0) := by
  have s : Tendsto (fun n => (P n).b*raise (P n)) atTop (𝓝 (pitchConstant C)) := by
    simpa only [dil,div_one,raise] using l.sharp
  have k := (l.length.mul (s.pow 2)).mul (mesh_negligible l.amplitude)
  rw [mul_zero] at k
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ k
  filter_upwards [l.amplitude.eventually (eventually_gt_atTop (1:ℝ))] with n i
  have g := gauge_pos i
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos g,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ g.le
  refine (length_change (dil n) e).trans_eq ?_
  have r := raise_pos (P n)
  rw [mesh]
  field_simp

theorem transfer (s : Tendsto (fun n => ratio (P n)) atTop (𝓝 b)) :
    Tendsto (fun n => ratio (units P e n)) atTop (𝓝 b) := by
  have h := (s.add (numerator l dil e)).div (denominator l dil e) one_ne_zero
  rw [add_zero,div_one] at h
  refine h.congr' ?_
  filter_upwards [l.amplitude.eventually (eventually_gt_atTop (1:ℝ))] with n i
  unfold ratio
  rw [Pi.div_apply,←add_div,show (P n).length-minLength+((units P e n).length-(P n).length)=
    (units P e n).length-minLength by ring,div_div_div_cancel_right₀ (gauge_pos i).ne']

end Normalize

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.length_change
#print axioms ClosedSimilarity.Limits.Excess.gauge_change
#print axioms ClosedSimilarity.Limits.Excess.Normalize.transfer
