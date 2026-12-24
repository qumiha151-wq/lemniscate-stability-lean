import SolitonClassification.Spiral.DepartureAngle
import SolitonClassification.Ray.PlaneRay

/-! # Physical supports, absence of earlier central visits and sharp-scale limits -/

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

open Ray (unitDir unit_dist unit_norm dunit)

section
variable (u : PeriodicSupportProfile a b L)
def dir (s : ℝ) := unitDir (angle u s)
def vec (s : ℝ) := ((u.q s:ℂ)+u.p s*Complex.I)*dir u s
def stress (s : ℝ) := ((u.k s:ℂ)^2/2+u.v s*Complex.I)*dir u s

@[simp] theorem dir_norm (s : ℝ) : ‖dir u s‖=1 := unit_norm _
@[simp] theorem dir_start : dir u 0=1 := by simp [dir,unitDir]

theorem dir_d (s : ℝ) : HasDerivAt (dir u) (u.k s * Complex.I * dir u s) s := by
  apply ((dunit _).scomp s (angle_d u s)).congr_deriv
  rw [Complex.real_smul,dir]
  ring

theorem vec_d (s : ℝ) : HasDerivAt (vec u) (dir u s) s := by
  apply (((u.dq s).ofReal_comp.add ((u.dp s).ofReal_comp.mul_const Complex.I)).mul
    (dir_d u s)).congr_deriv
  simp only [Pi.add_apply,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_neg]
  linear_combination (u.k s:ℂ)*u.p s*dir u s * Complex.I_sq

theorem stress_d (s : ℝ) : HasDerivAt (stress u) (F u s * Complex.I * dir u s) s := by
  apply (((((u.dk s).ofReal_comp.pow 2).div_const 2).add
    ((bend u s).ofReal_comp.mul_const Complex.I)).mul (dir_d u s)).congr_deriv
  simp [Complex.ofReal_sub,Pi.pow_apply]
  linear_combination (u.k s:ℂ)*u.v s*dir u s * Complex.I_sq

theorem vec_zero (s : ℝ) : vec u s=0 ↔ u.p s=0 ∧ u.q s=0 := by
  have e : dir u s ≠ 0 := norm_ne_zero_iff.mp (by simp)
  rw [vec,mul_eq_zero,or_iff_left e]
  constructor
  · intro g
    exact ⟨by simpa using congrArg Complex.im g,by simpa using congrArg Complex.re g⟩
  · rintro ⟨h,k⟩
    simp [h,k]

theorem support_vec (s : ℝ) :
    ((a:ℂ)+b*Complex.I)*vec u s = ((G u s:ℂ)-F u s*Complex.I)*dir u s := by
  simp only [vec,G,F,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_neg]
  linear_combination (b:ℂ)*u.p s*dir u s * Complex.I_sq

end

theorem Pin.vec_eq (p : Pin u t) : vec u t=0 :=
  (vec_zero u t).mpr ⟨p.normal,p.tangent⟩

end

/-! ## The outgoing arc approaches the initial ray and misses the center -/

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

@[simp] theorem zero : vec w.x 0 = 0 := (initial _ _).1.vec_eq

theorem tangent (i : r ∈ Icc L w.R) (j : s ∈ Icc (0:ℝ) (r^3)) :
    ‖dir w.x s - 1‖ ≤ w.bound r := by
  refine le_trans ?_ (w.angle_bound i j)
  simpa [dir,Ray.unitDir] using Ray.unit_dist (angle w.x s) 0

theorem straight (i : r ∈ Icc L w.R) (j : s ∈ Icc (0:ℝ) (r^3)) :
    ‖vec w.x s - s‖ ≤ w.bound r * s := by
  have p := norm_image_sub_le_of_norm_deriv_le_segment' (a := (0:ℝ)) (b := s)
    (f := fun t => vec w.x t - (t:ℂ)) (f' := fun t => dir w.x t - 1) (C := w.bound r)
    (fun t _ => ((vec_d _ _).sub (hasDerivAt_id' t).ofReal_comp).hasDerivWithinAt)
    (fun t h => w.tangent i ⟨h.1,h.2.le.trans j.2⟩) s (right_mem_Icc.mpr j.1)
  simpa using p

theorem avoids (p : w.bound w.R < 1) (j : s ∈ Ioc (0:ℝ) (w.R^3)) : vec w.x s ≠ 0 := by
  intro h
  have a := w.straight (right_mem_Icc.mpr w.order) ⟨j.1.le,j.2⟩
  rw [h,zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos j.1] at a
  exact a.not_gt (by simpa using mul_lt_mul_of_pos_right p j.1)

theorem tangent_at (i : r ∈ Icc L w.R) : ‖dir w.x (r^3) - 1‖ ≤ w.bound r :=
  w.tangent i ⟨zero_le_one.trans (one_le_pow₀ (w.box.one.trans i.1)),le_rfl⟩

end Arc

end

/-! ## The neutral component has the same small envelope as the angle -/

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

theorem force_small (i : r ∈ Icc L w.R) : |F w.x (r^3)| ≤ r^3 := by
  have p := w.box.one.trans i.1
  have m := (jet w.x r).parts.2.2.trans ((jet w.x r).EW.trans (w.strip.bound i))
  have h : |(jet w.x r).c| ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs]
    linarith only [m,pow_le_pow_left₀ w.box.height.le w.box.small 2]
  change |F w.x (r^3)/r^3| ≤ 1 at h
  rwa [abs_div,abs_of_pos (show 0 < r^3 by positivity),div_le_iff₀ (by positivity),one_mul] at h

theorem axial (i : r ∈ Icc L w.R) : |(jet w.x r).d| ≤ w.bound r := by
  have g := w.box.one.trans i.1
  have p : 0<r^3 := by positivity
  have n : |(G w.x (L^3)-L^3)/r^3|≤w.error*L^3 := by
    rw [abs_div,abs_of_pos p]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ g)).trans
      ((w.near.g _ ⟨zero_le_one.trans w.box.S,le_rfl⟩).trans
        (le_mul_of_one_le_right w.error0 w.box.S))
  have m := w.sweep i (f := fun s => (G w.x s-s)/r^3) n (by
    intro t ht
    have l := w.box.one.trans ht.1
    have e := (w.force_small ⟨ht.1,ht.2.trans i.2⟩).trans
      (pow_le_pow_left₀ (zero_le_one.trans l) ht.2 3)
    refine ⟨_,((dG _ _).sub (hasDerivAt_id' _)).div_const _,?_⟩
    rw [sub_right_comm,sub_self,zero_sub,abs_div,abs_neg,abs_mul,abs_of_pos p,div_le_iff₀ p]
    exact mul_le_mul_of_nonneg_left e (abs_nonneg _))
  rw [sub_div,div_self p.ne'] at m
  exact m

end Arc

end

/-! ## The launch error vanishes on the sharp pitch scale -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray (fade_pos fade_le fade_power)
variable {B : ℝ} {z : ℕ → Arc L A q K}
structure Far (z : ℕ → Arc L A q K) (B : ℝ) : Prop where
  large : Tendsto (fun n => (z n).R) atTop atTop
  speed : Tendsto (fun n => (z n).b*(z n).R^2) atTop (𝓝 B)

namespace Far
variable (e : Far z B)
include e

theorem sub {φ : ℕ → ℕ} (h : Tendsto φ atTop atTop) : Far (z ∘ φ) B :=
  ⟨e.large.comp h,e.speed.comp h⟩

theorem power {i : ℕ} (h : i≠0) : Tendsto (fun n => (z n).R^i) atTop atTop :=
  (tendsto_pow_atTop h).comp e.large

theorem speed_zero : Tendsto (fun n => (z n).b) atTop (𝓝 0) := by
  apply (e.speed.div_atTop (e.power (i:=2) (by decide))).congr
  exact fun n => mul_div_cancel_right₀ _ (pow_ne_zero 2 (z n).pos.ne')

theorem drift_zero : Tendsto (fun n => |(z n).b| * Real.log (z n).R) atTop (𝓝 0) := by
  have h : Tendsto (fun n => (z n).b*(z n).R) atTop (𝓝 0) := by
    apply (e.speed.div_atTop e.large).congr
    intro n
    have p := (z n).pos
    field_simp
  have i := h.abs
  simp only [abs_zero,abs_mul,abs_of_pos (z _).pos] at i
  exact squeeze_zero (fun n => mul_nonneg (abs_nonneg _) (Real.log_nonneg (z n).rn))
    (fun n => mul_le_mul_of_nonneg_left (Real.log_le_self (z n).pos.le) (abs_nonneg _)) i

theorem fade_zero : Tendsto (fun n => fade L (z n).R) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => (fade_pos _ _).le) _ ((e.power (i:=4) (by decide)).const_div_atTop (L^4))
  intro n
  have p := (z n).pos
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact fade_power (z n).box.base (z n).order

theorem size_zero : Tendsto (fun n => (z n).size) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (z n).size0) (fun n => (z n).slope_decay) ?_
  simpa using (((e.speed_zero.abs.const_mul 4).mul_const ((L^3)^2)).add
    (e.fade_zero.const_mul (24*L^2*q)))

theorem error_zero : Tendsto (fun n => (z n).error) atTop (𝓝 0) := by
  simpa [Arc.error] using e.size_zero.mul_const K

theorem loss_zero : Tendsto (fun n => (z n).loss (z n).R) atTop (𝓝 0) := by
  simpa [Arc.loss,mul_assoc] using
    (e.error_zero.mul_const (L^3+15)).add (e.drift_zero.const_mul 96)

theorem misses : ∀ᶠ n in atTop, ∀ s ∈ Ioc (0:ℝ) ((z n).R^3), vec (z n).x s ≠ 0 := by
  filter_upwards [e.loss_zero.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n h
  have k : (z n).bound (z n).R < 1 → ∀ s ∈ Ioc (0:ℝ) ((z n).R^3), vec (z n).x s ≠ 0 :=
    fun p _ i => (z n).avoids p i
  apply k
  unfold Arc.bound
  rw [Ray.fade_self]
  linarith only [h,(z n).box.small]

end Far

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.vec_d
#print axioms ClosedSimilarity.Limits.Spiral.stress_d
#print axioms ClosedSimilarity.Limits.Spiral.support_vec
#print axioms ClosedSimilarity.Limits.Spiral.Arc.straight
#print axioms ClosedSimilarity.Limits.Spiral.Arc.avoids
#print axioms ClosedSimilarity.Limits.Spiral.Arc.axial
#print axioms ClosedSimilarity.Limits.Spiral.Far.loss_zero
#print axioms ClosedSimilarity.Limits.Spiral.Far.misses
