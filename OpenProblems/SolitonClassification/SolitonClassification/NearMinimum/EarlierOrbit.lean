import SolitonClassification.NearMinimum.TransitionCoordinates

/-! # Every nontrivial frozen limit before the first contact inherits its sign -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}

/-- Three times the scalar section functional used in the paper. -/
def coord (v : Vector4) := v 0+v 1-v 2

theorem coord_cont : Continuous coord := by unfold coord;fun_prop

@[simp] theorem coord_line (t : ℝ) : coord (line t)=0 := by simp [line,coord]

theorem coord_flip (σ : ℝ) (v : Vector4) : coord (flip σ v)=σ*coord v := by
  simp [coord,Excess.flip]
  ring

theorem coord_size (v : Vector4) (t : ℝ) :
    |coord v|≤3*‖v-line t‖ := by
  have b (i : Fin 4) := norm_le_pi_norm (v-line t) i
  have a := b 0
  have c := b 1
  have d := b 2
  change |v 0-0|≤‖v-line t‖ at a
  change |v 1-0|≤‖v-line t‖ at c
  change |v 2-0|≤‖v-line t‖ at d
  rw [sub_zero] at a c d
  unfold coord
  exact (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans
    (by linarith only [a,c,d]))

theorem inlet_data (h : Inlet q v) :
    0<v 0 ∧ 0<v 1 ∧ 0< -v 2 ∧ 1/2≤v 3 ∧ v 2^2+v 3^2=1 ∧ coord v=q := by
  have r := h.triple le_rfl
  have m := h.vertical le_rfl
  have u := h.unit 0
  have a := h.section_value
  rw [ice_zero] at r m u a
  exact ⟨r.1,r.2.1,r.2.2,m,u,a⟩

theorem cone_bound (h : Inlet q v) : ‖v-Spiral.axis‖≤q := by
  obtain ⟨r,s,k,b,g,j⟩ := inlet_data h
  unfold coord at j
  have u : v 3≤1 := by nlinarith only [g,sq_nonneg (v 2)]
  have a : |v 3-1|≤ -v 2 := by
    apply le_of_sq_le_sq _ k.le
    rw [sq_abs,neg_sq]
    nlinarith only [g,mul_nonneg (show 0≤v 3 by linarith only [b]) (sub_nonneg.mpr u)]
  rw [pi_norm_le_iff_of_nonneg h.pos.le]
  intro m
  fin_cases m <;> simp [Spiral.axis,abs_le] <;>
    constructor <;> linarith only [r,s,k,j,(abs_le.mp a).1,(abs_le.mp a).2]

theorem signed_bound (h : Signed σ v) : ‖v-Spiral.axis‖≤σ*coord v := by
  obtain ⟨q,k⟩ := h.inlet
  have a := (inlet_data k).2.2.2.2.2
  rw [←coord_flip,←flip_norm h.sq,a]
  exact cone_bound k

theorem calm_bound (h : Calm v) : ‖v-Spiral.axis‖≤|coord v| := by
  by_cases k : v=Spiral.axis
  · rw [k,sub_self,norm_zero];exact abs_nonneg _
  obtain ⟨σ,d⟩ := either_side h k
  apply (signed_bound d).trans
  rcases cases_sign d.sq with rfl|rfl
  · rw [one_mul];exact le_abs_self _
  rw [neg_one_mul];exact neg_le_abs _
end Radial

end

/-! ## Frozen limits at earlier times, up to the first small sphere -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}

structure Before (Z : ℕ → Layer) (S : ℝ) (f : ℕ → ℝ) (v : Vector4)
    (u : ℕ → ℝ) (w : Vector4) : Prop where
  top : Marked Z S f v
  prior : ∀ᶠ n in atTop, u n≤f n
  near : Tendsto u atTop (𝓝 0)
  seed : Tendsto (fun n => (Z n).z (u n)) atTop (𝓝 w)

namespace Before
variable (a : Before Z S f v u w)
include a

theorem zoom (t : ℝ) :
    Tendsto (fun n => (Z n).zoom (u n) t) atTop (𝓝 (ice w t)) := by
  apply fast_limit (f:=fun n => (Z n).zoom (u n)) (x:=fun _ => t)
    (fun n => (Z n).ode _) a.top.fade_a a.top.fade_b _ tendsto_const_nhds
  simpa using a.seed

theorem small (h : ∀ᶠ n in atTop, u n+(Z n).d^2*t≤f n) :
    ‖ice w t-Spiral.axis‖≤ρ := by
  have i := a.near.add ((a.top.scale.pow 2).mul_const t)
  rw [zero_pow (by decide : 2≠0),zero_mul,add_zero] at i
  apply le_of_tendsto ((a.zoom t).sub_const Spiral.axis).norm
  filter_upwards [a.top.hit,i.eventually_const_lt (neg_lt_zero.mpr a.top.span),h] with n m b q
  exact m.closed ⟨b.le,q⟩

theorem calm : Calm w := by
  have h := a.top.unit.comp (tendsto_id.prodMk a.near)
  have l := tendsto_nhds_unique ((length_c.tendsto w).comp a.seed) h
  refine quiet l (fun t ht => le_trans (a.small ?_) (by unfold ρ;norm_num))
  exact a.prior.mono fun _ j => (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht)).trans j

end Before
end Radial

end

/-! ## Every nontrivial earlier limit is a translate with the same sign -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}

namespace Before
variable (a : Before Z S f v u w)
include a

theorem finite_past (h : w≠Spiral.axis) :
    ∃ l, ∃ᶠ n in atTop, l≤(Z n).lag (f n) (u n) := by
  by_contra! d
  have small (t : ℝ) : ice w t ∈ Metric.closedBall Spiral.axis ρ := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    apply a.small
    filter_upwards [d (-t)] with n k
    change (u n-f n)/(Z n).d^2< -t at k
    rw [div_lt_iff₀ (Z n).pos_sq] at k
    linarith only [k]
  obtain ⟨σ,b⟩ := either_side a.calm h
  obtain ⟨p,_,m⟩ := (isCompact_closedBall Spiral.axis ρ).exists_isMaxOn
    ⟨_,small 0⟩ drop_c.continuousOn
  obtain ⟨t,k⟩ := (b.growth.eventually_gt_atTop (drop p)).exists
  exact k.not_ge (m (small t))

theorem follows (h : w≠Spiral.axis) : ∃ t≤0, w=ice v t := by
  obtain ⟨l,d⟩ := a.finite_past h
  let r := fun n => (Z n).lag (f n) (u n)
  have a₀ : ∃ᶠ n in atTop, r n ∈ Icc l 0 := by
    refine (d.and_eventually a.prior).mono fun n b => ⟨b.1,?_⟩
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr b.2) (Z n).pos_sq.le
  obtain ⟨t,j,φ,i,k⟩ := (isCompact_Icc.tendsto_subseq' a₀)
  refine ⟨t,j.2,tendsto_nhds_unique (a.seed.comp i.tendsto_atTop) ?_⟩
  have g := (a.top.sub i.tendsto_atTop).zoom k
  simp only [Function.comp_def,r,Layer.zoom_lag] at g
  exact g

theorem inherits (b : Signed σ v) (h : w≠Spiral.axis) : Signed σ w := by
  obtain ⟨t,j,k⟩ := a.follows h
  obtain ⟨q,m⟩ := b.inlet
  have c := m.positive j
  simp only [←flip_ice b.sq,←k] at c
  exact ⟨b.sq,_,flip_calm b.sq a.calm,c,by rw [ice_zero]⟩

end Before
end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.coord_size
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.cone_bound
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.calm_bound
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Before.calm
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Before.follows
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Before.inherits
