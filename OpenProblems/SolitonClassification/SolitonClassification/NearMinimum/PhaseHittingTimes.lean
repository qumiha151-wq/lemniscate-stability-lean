import SolitonClassification.NearMinimum.FixedArclength

/-! # Convergence of inverse times in the same normalization -/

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
variable {l : Launch} {σ t a b x y T M H C D : ℝ} {F : ℝ → ℝ} {v : Vector4}



variable {S K L U R Z : ℝ}

namespace Stretch
variable (h : Stretch M H l σ a b F)
include h

theorem forward (i : x∈Icc a b) (j : y∈Icc a b) (m : x≤y) :
    y-x≤4*(F y-F x) := by
  have d := Ray.rises (f:=fun t => 4*F t-t) m (by
    intro t k
    have u : t∈Icc a b := ⟨i.1.trans k.1,k.2.trans j.2⟩
    have c := h.clear t u
    exact ⟨_,((h.lift.derivative _ (h.fast.expand u)).const_mul 4).sub (hasDerivAt_id' t),
      by linarith only [c.speed.1,c.one]⟩)
  linarith only [d]

theorem backward (i : x∈Icc a b) (j : y∈Icc a b) :
    |y-x|≤4* |F y-F x| := by
  rcases le_total x y with m|m
  · rw [abs_of_nonneg (sub_nonneg.mpr m)]
    exact (h.forward i j m).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  rw [abs_sub_comm,abs_sub_comm (F y),abs_of_nonneg (sub_nonneg.mpr m)]
  exact (h.forward j i m).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

end Stretch
end Cubic

end

/-! ## Inverse times at fixed phase lie inside a fixed arclength interval -/

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {v : Vector4} {σ τ q x y a t b S T K C ε : ℝ}
variable {d r s A B : ℕ → ℝ} {l m : ℕ → Launch} {φ : ℕ → ℕ}
variable {F G : ℕ → ℝ → ℝ}

variable {H M U X Y : ℝ} {Z Q : ℕ → ℝ → ℝ}

def invTime (F : ℕ → ℝ → ℝ) (a : ℝ) (A : ℕ → ℝ) (t : ℝ) (n : ℕ) :=
  inverse (F n) a (A n) t

structure LiftSequence (l : ℕ → Launch) (σ a : ℝ) (A : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ) : Prop where
  long : Tendsto A atTop atTop
  regular : ∃ M H, ∀ᶠ n in atTop, Stretch M H (l n) σ a (A n) (F n)

namespace LiftSequence
variable (f : LiftSequence l σ a A F)
include f

theorem active : Active l σ F := by
  obtain ⟨M,H,h⟩ := f.regular
  intro T
  filter_upwards [h,f.long.eventually_ge_atTop T] with n j k
  exact j.lift.restrict k

theorem late : 1≤a := by
  obtain ⟨_,_,h⟩ := f.regular
  exact h.exists.choose_spec.late

theorem locate (c : Settled l σ v) (h : a≤S) :
    ∀ᶠ t in atTop, ∃ T, ∀ᶠ n in atTop, invTime F a A t n∈Icc S T ∧
      F n (invTime F a A t n)=raw t := by
  obtain ⟨M,H,u⟩ := f.regular
  obtain ⟨L,_,s⟩ := c.phase_bound f.active (zero_le_one.trans (f.late.trans h))
  filter_upwards [raw_far.eventually_gt_atTop (L+crest)] with t p
  let T := S+4*(raw t+L-crest)
  refine ⟨T,?_⟩
  filter_upwards [u,s,f.long.eventually_ge_atTop S,f.long.eventually_ge_atTop T] with n g r i j
  have e : S∈Icc a (A n) := ⟨h,i⟩
  have k := g.fast.rise.inc.monotoneOn
  have y : F n S≤raw t := by linarith only [(abs_le.mp r).2,p]
  have z : raw t≤F n (A n) := by
    have m := g.forward e (right_mem_Icc.mpr g.order) i
    unfold T at j
    linarith only [m,j,(abs_le.mp r).1]
  obtain ⟨l,w⟩ := g.fast.rise.value
    (show raw t∈Icc (F n a) (F n (A n)) from
      ⟨(k (left_mem_Icc.mpr g.order) e h).trans y,z⟩)
  have b := (g.fast.rise.inc.le_iff_le e l).mp (y.trans_eq w.symm)
  refine ⟨⟨b,?_⟩,w⟩
  unfold invTime inverse T
  linarith only [g.forward e l b,w,(abs_le.mp r).1]

end LiftSequence
end Cubic

end

/-! ## Change of the hitting time at a prescribed phase -/

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {v : Vector4} {σ τ q x y a t b S T K C ε : ℝ}
variable {d r s A B : ℕ → ℝ} {l m : ℕ → Launch} {φ : ℕ → ℕ}
variable {F G : ℕ → ℝ → ℝ}

variable {H M U X Y : ℝ} {Z Q : ℕ → ℝ → ℝ}

theorem Companion.unscaled (h : Companion d l m σ v) :
    Companion (fun _ => 1) l m σ v := by
  refine ⟨h.cold,h.start.left,h.start.right,?_⟩
  simpa only [inv_one,one_smul,sub_self] using h.start.right.sub h.start.left

theorem Companion.time (h : Companion d l m σ v) (f : LiftSequence l σ a A F)
    (g : LiftSequence m σ b B G)
    (p : ∀ᶠ n in atTop, r n∈Icc (max a b) T ∧ F n (r n)=raw t)
    (q : ∀ᶠ n in atTop, s n∈Icc (max a b) T ∧ G n (s n)=raw t) :
    Tendsto (fun n => (s n-r n)/d n) atTop (𝓝 0) := by
  obtain ⟨M,H,j⟩ := g.regular
  have k := (h.phase f.active g.active (r:=r) (T:=T) (p.mono fun _ e =>
    ⟨zero_le_one.trans (f.late.trans ((le_max_left ..).trans e.1.1)),e.1.2⟩)).abs.const_mul 4
  rw [abs_zero,mul_zero] at k
  refine squeeze_zero_norm' ?_ k
  filter_upwards [p,q,j,g.long.eventually_ge_atTop T] with n i z w x
  have u := w.backward (x:=s n) (y:=r n)
    ⟨(le_max_right ..).trans z.1.1,z.1.2.trans x⟩ ⟨(le_max_right ..).trans i.1.1,i.1.2.trans x⟩
  rw [z.2,←i.2,abs_sub_comm (r n)] at u
  rw [Real.norm_eq_abs,abs_div,abs_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right u (abs_nonneg _)

structure CloseTimes (d r s : ℕ → ℝ) : Prop where
  on_arc : ∃ T, ∀ᶠ n in atTop, r n∈Icc 0 T ∧ s n∈Icc 0 T
  together : Tendsto (fun n => s n-r n) atTop (𝓝 0)
  difference : Tendsto (fun n => (s n-r n)/d n) atTop (𝓝 0)

end Cubic

end

/-! ## Both inverse arclengths are asymptotically equal at fixed phase -/

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {v : Vector4} {σ τ q x y a t b S T K C ε : ℝ}
variable {d r s A B : ℕ → ℝ} {l m : ℕ → Launch} {φ : ℕ → ℕ}
variable {F G : ℕ → ℝ → ℝ}

variable {H M U X Y : ℝ} {Z Q : ℕ → ℝ → ℝ}

theorem Companion.inverse_times (h : Companion d l m σ v) (f : LiftSequence l σ a A F)
    (g : LiftSequence m σ b B G) :
    ∀ᶠ t in atTop, CloseTimes d (invTime F a A t) (invTime G b B t) := by
  filter_upwards [f.locate h.left (le_max_left a b),g.locate h.right (le_max_right a b)]
    with t p q
  obtain ⟨L,u⟩ := p
  obtain ⟨K,w⟩ := q
  let r := invTime F a A t
  let s := invTime G b B t
  have i : ∀ᶠ n in atTop, r n∈Icc (max a b) (max L K) ∧ F n (r n)=raw t :=
    u.mono fun _ y => ⟨Icc_subset_Icc_right (le_max_left ..) y.1,y.2⟩
  have j : ∀ᶠ n in atTop, s n∈Icc (max a b) (max L K) ∧ G n (s n)=raw t :=
    w.mono fun _ y => ⟨Icc_subset_Icc_right (le_max_right ..) y.1,y.2⟩
  refine ⟨⟨max L K,?_⟩,?_,h.time f g i j⟩
  · have z := zero_le_one.trans (f.late.trans (le_max_left a b))
    filter_upwards [i,j] with n x y
    exact ⟨Icc_subset_Icc_left z x.1,Icc_subset_Icc_left z y.1⟩
  simpa only [div_one] using h.unscaled.time f g i j

theorem CloseTimes.sub (p : CloseTimes d r s) (i : Tendsto φ atTop atTop) :
    CloseTimes (d ∘ φ) (r ∘ φ) (s ∘ φ) := by
  obtain ⟨T,j⟩ := p.on_arc
  exact ⟨⟨T,i.eventually j⟩,p.together.comp i,p.difference.comp i⟩

theorem CloseTimes.limit (p : CloseTimes d r s) (i : Tendsto r atTop (𝓝 x)) :
    Tendsto s atTop (𝓝 x) := by
  simpa only [sub_add_cancel,zero_add] using p.together.add i

end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Stretch.backward
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.LiftSequence.active
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.LiftSequence.locate
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Companion.time
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Companion.inverse_times
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.CloseTimes.limit
