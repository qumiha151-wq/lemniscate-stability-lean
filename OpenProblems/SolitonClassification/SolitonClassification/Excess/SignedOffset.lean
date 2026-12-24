import SolitonClassification.Excess.FrozenRest
import SolitonClassification.Spiral.TransferOffset

/-! # Both exit signs and one universal scattering coefficient -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

open Spiral Spiral.Frame
variable {p v : Vector4} {s t a b c r q : ℝ}

variable {α : Type} {l : Filter α}
open Metric

variable {σ : ℝ} {z : ℝ → Vector4}

def flip (σ : ℝ) (p : Vector4) : Vector4 := ![σ*p 0, σ*p 1, σ*p 2, p 3]

theorem cases_sign (h : σ^2=1) : σ=1 ∨ σ= -1 :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (one_pow 2).symm)

theorem flip_c (σ : ℝ) : Continuous (flip σ) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [flip] <;> fun_prop

@[simp] theorem flip_one (p : Vector4) : flip 1 p=p := by
  funext i
  fin_cases i <;> simp [flip]

theorem flip_ode (h : σ^2=1) (e : Solves (driven a b) z) :
    Solves (driven a (σ*b)) (fun t => flip σ (z t)) := by
  intro t
  have g := hasDerivAt_pi.mp (e t)
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact (g 0).const_mul σ
  · apply ((g 1).const_mul σ).congr_deriv
    simp [driven,flip]
    linear_combination σ*(z t 0)^3/2*h
  · apply ((g 2).const_mul σ).congr_deriv
    simp [driven,flip];ring
  · apply (g 3).congr_deriv
    simp [driven,flip]
    linear_combination -(z t 0*z t 2)*h

theorem flip_ice (h : σ^2=1) (p : Vector4) :
    (fun t => flip σ (ice p t))=ice (flip σ p) :=
  unique (by simpa only [mul_zero] using flip_ode h (travel_d 0 0 p)) (by simp)

theorem flip_length (h : σ^2=1) (p : Vector4) :
    lengthSq (flip σ p)=lengthSq p := by simp [lengthSq,flip,mul_pow,h]

theorem flip_mag (h : σ^2=1) (p : Vector4) : mag (flip σ p)=mag p := by
  simp [mag,flip,mul_pow,h]

theorem flip_drop (h : σ^2=1) (p : Vector4) : drop (flip σ p)=drop p := by
  simp [drop,rad,flip,mul_pow,h]
  linear_combination (p 1*p 2)*h

theorem flip_impact (h : σ^2=1) (p : Vector4) : impact (flip σ p)=σ*impact p := by
  unfold impact root across
  rw [flip_mag h]
  simp only [side,flip,Matrix.cons_val_zero,Matrix.cons_val_one,mul_pow,h,one_mul]
  change _*((_*(σ*p 2)-σ*p 1*p 3)/_)=_
  ring

theorem flip_drift (h : σ^2=1) (p : Vector4) : drift (flip σ p)=drift p := by
  unfold drift shape root
  rw [flip_mag h]
  simp only [flip,Matrix.cons_val_zero,div_pow,mul_pow,h,one_mul]

end

/-! ## One universal signed scattering constant for all small exits -/

section

open Spiral Spiral.Frame
variable {p v : Vector4} {s t a b c r q : ℝ}

variable {α : Type} {l : Filter α}
open Metric

variable {σ : ℝ} {z : ℝ → Vector4}

theorem flip_norm (h : σ^2=1) (p : Vector4) :
    ‖flip σ p-Spiral.axis‖ = ‖p-Spiral.axis‖ := by
  have e (i : Fin 4) : ‖(flip σ p-Spiral.axis) i‖=‖(p-Spiral.axis) i‖ := by
    rcases cases_sign h with rfl|rfl
    · simp
    · fin_cases i <;> simp [Spiral.axis,flip]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    exact fun i => (e i).trans_le (norm_le_pi_norm _ i)
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  exact fun i => (e i).symm.trans_le (norm_le_pi_norm _ i)

theorem flip_calm (h : σ^2=1) (g : Calm p) : Calm (flip σ p) := by
  refine quiet (by rw [flip_length h];simpa [lengthSq] using g.unit 0) ?_
  intro t i
  rw [← flip_ice h,flip_norm h]
  exact g.small _ i

structure Signed (σ : ℝ) (p : Vector4) : Prop where
  sq : σ^2=1
  inlet : ∃ q, Inlet q (flip σ p)

theorem either_side (e : Calm p) (k : p≠Spiral.axis) : ∃ σ, Signed σ p := by
  have m : (originJet p).u ≠ 0 := by
    intro h
    apply k
    apply e.resolve axis_calm (t:=0) le_rfl
    rw [ice_zero,ice_zero,h]
    simp [Spiral.axis,originJet,Ray.Jet.u]
  obtain i|i := lt_or_gt_of_ne m
  · refine ⟨-1,by norm_num,_,flip_calm (by norm_num : (-1:ℝ)^2=1) e,neg_pos.mpr i,?_⟩
    simp [originJet,flip,Ray.Jet.u]
    ring
  refine ⟨1,by norm_num,?_⟩
  rw [flip_one]
  exact ⟨_,e,i,by rw [ice_zero]⟩

def seed := (inlet_exists (q:=1/10^12) (by norm_num) le_rfl).exists.choose
theorem seed_inlet : Inlet (1/10^12) seed :=
  (inlet_exists (q:=1/10^12) (by norm_num) le_rfl).exists.choose_spec
def Cf := seed_inlet.coefficient
theorem Cf_negative : Cf ≤ -1/100 := seed_inlet.negative

namespace Signed
variable (g : Signed σ p)
include g

theorem growth : Tendsto (fun t => drop (ice p t)) atTop atTop := by
  obtain ⟨q,u⟩ := g.inlet
  have e : Tendsto (fun t => drop (ice (flip σ p) t)) atTop atTop :=
    u.signed.choose_spec.2.2.1
  exact e.congr fun t => by rw [← flip_ice g.sq,flip_drop g.sq]

theorem offset :
    Tendsto (fun t => impact (ice p t)) atTop (𝓝 (σ*Cf)) := by
  obtain ⟨q,u⟩ := g.inlet
  rw [Cf,seed_inlet.agree u]
  apply (u.impact.const_mul σ).congr
  intro t
  rw [← flip_ice g.sq,flip_impact g.sq,←mul_assoc,←pow_two,g.sq,one_mul]

theorem pos (i : 0≤t) : 0<mag (ice p t) := by
  obtain ⟨q,u⟩ := g.inlet
  have e := u.drop_pos.trans_le (u.floor_le i)
  rw [← flip_ice g.sq,flip_mag g.sq] at e
  exact e

end Signed

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.flip_ode
#print axioms ClosedSimilarity.Limits.Excess.flip_impact
#print axioms ClosedSimilarity.Limits.Excess.either_side
#print axioms ClosedSimilarity.Limits.Excess.Signed.growth
#print axioms ClosedSimilarity.Limits.Excess.Signed.offset
#print axioms ClosedSimilarity.Limits.Excess.Cf_negative
