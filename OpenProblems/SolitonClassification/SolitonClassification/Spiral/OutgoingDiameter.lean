import SolitonClassification.Spiral.StraightDeparture

/-! # Convergence of the whole outgoing arc and vanishing scaled stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray.Jet
variable {δ : ℝ} {y : ℝ → Jet} {z : Jet}

open Ray (fade_pos fade_le fade_power)
namespace Arc
variable (w : Arc L A q K)

theorem loss_le (i : r ∈ Icc L w.R) : w.loss r ≤ w.loss w.R := by
  have a := Real.log_le_log (lt_of_lt_of_le zero_lt_one (w.box.one.trans i.1)) i.2
  unfold loss
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left a (by positivity))

theorem fade_at (i : r ∈ Icc L w.R) :
    fade r w.R ≤ Real.exp (w.R*(r^3-w.R^3)/4) := by
  apply Real.exp_le_exp.mpr
  have p := w.box.one.trans i.1
  unfold Ray.clock4
  linarith only [mul_nonneg (by positivity : 0≤r^3) (sub_nonneg.mpr i.2)]

theorem bound_at (i : r ∈ Icc L w.R) :
    w.bound r ≤ w.loss w.R + 15*q*Real.exp (w.R*(r^3-w.R^3)/4) :=
  add_le_add (w.loss_le i)
    (mul_le_mul_of_nonneg_left (w.fade_at i) (mul_nonneg (by norm_num) w.box.height.le))

theorem vec_lip (a b : ℝ) : ‖vec w.x a - vec w.x b‖ ≤ |a-b| := by
  simpa using (convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := dir w.x) (C := 1) (fun r _ => (vec_d w.x r).hasDerivWithinAt)
    (fun r _ => (dir_norm _ _).le) (mem_univ b) (mem_univ a))

theorem vector_out (i : r ∈ Icc L w.R) (j : s ∈ Icc (0:ℝ) (w.R^3)) :
    ‖vec w.x s - s‖ ≤ w.bound r * w.R^3 + 2*(w.R^3-r^3) := by
  have p := w.box.one.trans i.1
  have v := pow_le_pow_left₀ (zero_le_one.trans p) i.2 3
  have n : 0 ≤ w.bound r := le_trans (mul_nonneg w.error0 (zero_le_one.trans w.box.S))
    (w.initial_bound i.1)
  rcases le_total s (r^3) with h|h
  · exact (w.straight i ⟨j.1,h⟩).trans ((mul_le_mul_of_nonneg_left j.2 n).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (sub_nonneg.mpr v))))
  have k := norm_sub_le_norm_sub_add_norm_sub (vec w.x s) (vec w.x (r^3)) (s:ℂ)
  have b := norm_sub_le_norm_sub_add_norm_sub (vec w.x (r^3)) (↑(r^3):ℂ) (s:ℂ)
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h)] at b
  have e := w.vec_lip s (r^3)
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at e
  linarith only [j.2,k,b,e,w.straight i (right_mem_Icc.mpr
    (show 0≤r^3 by positivity)),mul_le_mul_of_nonneg_left v n]

end Arc

end

/-! ## Uniform convergence of the entire outgoing arc -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray.Jet
variable {δ : ℝ} {y : ℝ → Jet} {z : Jet}

open Ray (fade_pos fade_le fade_power)
namespace Arc
variable (w : Arc L A q K)

def path (t : ℝ) := vec w.x (w.R^3*t) / (w.R:ℂ)^3
def force (t : ℝ) := stress w.x (w.R^3*t) / (w.R:ℂ)^6
def defect := w.loss w.R + 15*q*Real.exp (-w.R/4) + 2/w.R^3

theorem scaled_time (i : t ∈ Icc (0:ℝ) 1) : w.R^3*t ∈ Icc (0:ℝ) (w.R^3) :=
  ⟨mul_nonneg (pow_nonneg w.pos.le _) i.1,mul_le_of_le_one_right (pow_nonneg w.pos.le _) i.2⟩

theorem ray (p : L^3+1≤w.R^3) (i : t ∈ Icc (0:ℝ) 1) :
    ‖w.path t - t‖ ≤ w.defect := by
  obtain ⟨r,k,h⟩ := intermediate_value_Icc w.order
    (show ContinuousOn (fun r : ℝ => r^3) (Icc L w.R) by fun_prop)
    (show w.R^3-1 ∈ Icc (L^3) (w.R^3) from ⟨by linarith,by linarith⟩)
  change r^3 = _ at h
  have a := w.pos
  have e : w.path t - t = (vec w.x (w.R^3*t) - ↑(w.R^3*t)) / (w.R:ℂ)^3 := by
    have c : (w.R:ℂ)≠0 := by exact_mod_cast a.ne'
    unfold path
    push_cast
    field_simp
  rw [e,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a,
    div_le_iff₀ (by positivity)]
  have y := w.bound_at k
  rw [show w.R*(r^3-w.R^3)= -w.R by rw [h];ring] at y
  have d := w.vector_out k (w.scaled_time i)
  unfold defect
  rw [add_mul,div_mul_cancel₀ _ (by positivity : w.R^3≠0)]
  linarith only [d,h,mul_le_mul_of_nonneg_right y (pow_nonneg a.le 3)]

end Arc

variable {B : ℝ} {zs : ℕ → Arc L A q K}
namespace Far
variable (e : Far zs B)
include e

theorem defect_zero : Tendsto (fun n => (zs n).defect) atTop (𝓝 0) := by
  have v : Tendsto (fun n => -(zs n).R/4) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp e.large).atBot_div_const (by norm_num)
  simpa [Arc.defect,Function.comp_def] using
    (e.loss_zero.add ((Real.tendsto_exp_atBot.comp v).const_mul (15*q))).add
      ((e.power (i:=3) (by decide)).const_div_atTop 2)

theorem segment : TendstoUniformlyOn (fun n => (zs n).path) (fun t => (t:ℂ))
    atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε p
  filter_upwards [e.defect_zero.eventually_lt_const p,
    (e.power (i:=3) (by decide)).eventually (eventually_ge_atTop (L^3+1))] with n h g
  intro t ht
  rw [dist_comm,dist_eq_norm]
  exact ((zs n).ray g ht).trans_lt h

end Far

end

/-! ## Uniform stress decay before the return -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray.Jet
variable {δ : ℝ} {y : ℝ → Jet} {z : Jet}

open Ray (fade_pos fade_le fade_power)
namespace Arc
variable (w : Arc L A q K)

theorem error_small : w.error ≤ 1 := by
  have i := mul_le_mul_of_nonneg_right (max_le w.pitch w.slope) w.box.factor.le
  unfold error size
  linarith only [i,w.box.tight,w.box.small]

theorem coarse (i : s ∈ Icc (0:ℝ) (w.R^3)) :
    |w.x.k s| ≤ w.R ∧ |w.x.v s| ≤ w.R^2 := by
  rcases le_total s (L^3) with h|h
  · exact ⟨(w.near.k s ⟨i.1,h⟩).trans (w.error_small.trans w.rn),
      (w.near.v s ⟨i.1,h⟩).trans (w.error_small.trans (one_le_pow₀ w.rn))⟩
  obtain ⟨r,j,rfl⟩ := intermediate_value_Icc w.order
    (show ContinuousOn (fun r : ℝ => r^3) (Icc L w.R) by fun_prop) ⟨h,i.2⟩
  have p := w.box.one.trans j.1
  have n {v : ℝ} (e : v^2 ≤ (jet w.x r).E) : |v|≤1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs]
    linarith only [e,(jet w.x r).EW,w.strip.bound j,pow_le_pow_left₀ w.box.height.le w.box.small 2]
  have k := n (jet w.x r).parts.1
  have v := n (jet w.x r).parts.2.1
  change |w.x.k (r^3)/r|≤1 at k
  change |w.x.v (r^3)/r^2|≤1 at v
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le p),div_le_iff₀ (by positivity),one_mul] at k
  rw [abs_div,abs_of_pos (show 0<r^2 by positivity),div_le_iff₀ (by positivity),one_mul] at v
  exact ⟨k.trans j.2,v.trans (pow_le_pow_left₀ (zero_le_one.trans p) j.2 2)⟩

theorem stress_cap (i : s ∈ Icc (0:ℝ) (w.R^3)) : ‖stress w.x s‖ ≤ 2*w.R^2 := by
  obtain ⟨a,b⟩ := w.coarse i
  rw [stress,norm_mul,dir_norm,mul_one]
  apply le_trans (norm_add_le _ _)
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_I,mul_one,Complex.norm_ofNat]
  linarith only [pow_le_pow_left₀ (abs_nonneg _) a 2,b,sq_nonneg w.R]

theorem force_cap (i : t ∈ Icc (0:ℝ) 1) : ‖w.force t‖ ≤ 2/w.R^4 := by
  have p := w.pos
  rw [force,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  refine (div_le_div_of_nonneg_right (w.stress_cap (w.scaled_time i))
    (by positivity : 0≤w.R^6)).trans ?_
  exact le_of_eq (by field_simp)

end Arc

theorem Far.no_stress {B : ℝ} {zs : ℕ → Arc L A q K} (e : Far zs B) :
    TendstoUniformlyOn (fun n => (zs n).force) (fun _ => 0) atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε p
  filter_upwards [((e.power (i:=4) (by decide)).const_div_atTop 2).eventually_lt_const p] with n h
  intro t ht
  rw [dist_zero_left]
  exact ((zs n).force_cap ht).trans_lt h

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Arc.bound_at
#print axioms ClosedSimilarity.Limits.Spiral.Arc.vector_out
#print axioms ClosedSimilarity.Limits.Spiral.Arc.ray
#print axioms ClosedSimilarity.Limits.Spiral.Far.segment
#print axioms ClosedSimilarity.Limits.Spiral.Arc.force_cap
#print axioms ClosedSimilarity.Limits.Spiral.Far.no_stress
