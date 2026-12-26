import SolitonClassification.NearMinimum.PhaseHittingTimes

/-! # All five entry estimates at the prescribed phase -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {v : Vector4} {σ τ q x y a t b S T K C ε : ℝ}
variable {d r s A B : ℕ → ℝ} {l m : ℕ → Launch} {φ : ℕ → ℕ}
variable {F G : ℕ → ℝ → ℝ}

variable {H M U X Y : ℝ} {Z Q : ℕ → ℝ → ℝ}

theorem CloseTimes.eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : CloseTimes d r s) {H J : ℕ → ℝ → E}
    (h : ∀ n x, HasDerivAt (H n) (J n x) x)
    (u : ∀ T, ∃ C>0, ∀ᶠ n in atTop, ∀ x∈Icc 0 T, ‖J n x‖≤C) :
    Tendsto (fun n => (d n)⁻¹ • (H n (s n)-H n (r n))) atTop (𝓝 0) := by
  obtain ⟨T,g⟩ := p.on_arc
  obtain ⟨C,_,i⟩ := u T
  have a := p.difference.norm.const_mul C
  rw [norm_zero,mul_zero] at a
  refine squeeze_zero_norm' ?_ a
  filter_upwards [g,i] with n b k
  have f := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (h n t).hasDerivWithinAt) k b.1 b.2
  rw [norm_smul,norm_div,←mul_div_assoc,norm_inv,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right f (norm_nonneg _)

theorem Settled.path_change (p : Settled l σ v) (q : CloseTimes d r s) :
    Tendsto (fun n => (d n)⁻¹ • ((l n).path (s n)-(l n).path (r n))) atTop (𝓝 0) := by
  apply q.eval (H:=fun n => (l n).path) (J:=fun n x => system ((l n).path x))
    (fun n => (l n).path_d)
  intro T
  have b := p.bound T (fun z => ‖system z‖) fun _ _ => regular.continuous.norm.continuousAt
  simpa only [abs_norm] using b

theorem Settled.turn_change (p : Settled l σ v) (q : CloseTimes d r s) :
    Tendsto (fun n => ((l n).integral (s n)-(l n).integral (r n))/d n) atTop (𝓝 0) := by
  have e := q.eval (H:=fun n => (l n).integral) (J:=fun n x => (l n).curve x 0)
    (fun n => (l n).integral_d) (by
      intro T
      simp only [Real.norm_eq_abs]
      exact p.bound T (fun z => z.2.2 0) (by intros;fun_prop))
  simpa only [smul_eq_mul,div_eq_inv_mul] using e

end Cubic

end

/-! ## Transport smooth observations to the common prescribed phase -/

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {v : Vector4} {σ τ q x y a t b S T K C ε : ℝ}
variable {d r s A B : ℕ → ℝ} {l m : ℕ → Launch} {φ : ℕ → ℕ}
variable {F G : ℕ → ℝ → ℝ}

variable {H M U X Y : ℝ} {Z Q : ℕ → ℝ → ℝ}

namespace Companion
variable (h : Companion d l m σ v)
include h

theorem moved_path (p : CloseTimes d r s) (i : Tendsto r atTop (𝓝 x)) :
    Vary d (fun n => (l n).path (r n)) (fun n => (m n).path (s n)) (limitPath v x) 0 := by
  obtain ⟨T,k⟩ := p.on_arc
  have a := (h.same i (k.mono fun _ e => e.1.1)).delta
  refine ⟨h.left.path i,h.right.path (p.limit i),?_⟩
  simpa only [←smul_add,sub_add_sub_cancel,add_zero] using (h.right.path_change p).add a

theorem moved_obs (p : CloseTimes d r s) {H : Input → ℝ}
    (u : ∀ z : Input, 0<mag z.2.2 → ContDiffAt ℝ 1 H z) :
    Tendsto (fun n => (H ((m n).path (s n))-H ((l n).path (r n)))/d n) atTop (𝓝 0) := by
  obtain ⟨T,k⟩ := p.on_arc
  apply Passage.Compare.unique_limit
  intro φ j
  obtain ⟨x,b,ψ,c,y⟩ := isCompact_Icc.tendsto_subseq' (x:=r ∘ φ)
    (j.tendsto_atTop.eventually (k.mono fun _ e => e.1)).frequently
  have f := (j.comp c).tendsto_atTop
  have a := (h.sub f).moved_path (p.sub f) (x:=x) y
  exact ⟨ψ,c,(smooth_zero a (u (limitPath v x) (h.cold.pos b.1))).real⟩

theorem moved_angle (p : CloseTimes d r s) :
    Tendsto (fun n => ((m n).integral (s n)-(l n).integral (r n))/d n) atTop (𝓝 0) := by
  obtain ⟨T,k⟩ := p.on_arc
  have b := h.angle (r:=r) (k.mono fun _ e => e.1)
  simpa only [←add_div,sub_add_sub_cancel,add_zero] using (h.right.turn_change p).add b

end Companion
end Cubic

end

/-! ## All five initial comparisons at a fixed sufficiently large phase -/

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {v : Vector4} {σ τ q x y a t b S T K C ε : ℝ}
variable {d r s A B : ℕ → ℝ} {l m : ℕ → Launch} {φ : ℕ → ℕ}
variable {F G : ℕ → ℝ → ℝ}

variable {H M U X Y : ℝ} {Z Q : ℕ → ℝ → ℝ}

def takeView (l : ℕ → Launch) (σ : ℝ) (r : ℕ → ℝ) (F : ℕ → ℝ → ℝ)
    (a : ℝ) (A : ℕ → ℝ) (n : ℕ) := (l n).view σ (r n) (inverse (F n) a (A n))

theorem Companion.entry (h : Companion d l m σ v) (f : LiftSequence l σ a A F)
    (g : LiftSequence m σ b B G) (r : ℕ → ℝ) :
    Entry d (takeView l σ r F a A) (takeView m σ r G b B) := by
  have k := h.inverse_times f g
  have j (z : Input) : ContDiffAt ℝ 1 (fun u : Input => u.2.2) z := by fun_prop
  constructor
  · filter_upwards [k] with t i
    exact h.moved_obs i (H:=fun z => (root z.2.2/t)^3)
      fun z p => (((Smooth.radius p).comp (g:=root) (f:=fun z : Input => z.2.2) z (j z)).div_const t).pow 3
  · filter_upwards [k] with t i
    exact h.moved_obs i (H:=fun z => -along z.2.2)
      fun z p => ((Smooth.longitudinal p).comp (g:=along) (f:=fun z : Input => z.2.2) z (j z)).neg
  · filter_upwards [k] with t i
    exact h.moved_obs i (H:=fun z => across z.2.2) fun z p => (Smooth.transverse p).comp (g:=across) (f:=fun z : Input => z.2.2) z (j z)
  · filter_upwards [k] with t i
    exact h.moved_obs i (H:=fun z => Jc z.1 z.2.2) fun _ p => Smooth.corrected p
  filter_upwards [k] with t i
  apply (h.moved_angle i).congr
  intro n
  simp only [delta,diff,takeView,Launch.view,sub_sub_sub_cancel_right,invTime]

end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Settled.path_change
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Settled.turn_change
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Companion.moved_obs
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Companion.moved_angle
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Companion.entry
