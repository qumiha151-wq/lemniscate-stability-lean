import SolitonClassification.NearMinimum.CompactPhaseChange

/-! # Recover the fixed arclength bounds from the radial comparison -/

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

structure Settled (l : ℕ → Launch) (σ : ℝ) (v : Vector4) : Prop where
  cold : Excess.Signed σ v
  start : Tendsto (fun n => (l n).input) atTop (𝓝 (0,0,v))

theorem Companion.left (h : Companion d l m σ v) : Settled l σ v := ⟨h.cold,h.start.left⟩
theorem Companion.right (h : Companion d l m σ v) : Settled m σ v := ⟨h.cold,h.start.right⟩

def limitPath (v : Vector4) (x : ℝ) : Input := (0,0,ice v x)

theorem limitPath_d (v : Vector4) : Solves system (limitPath v) := adjoin (travel_d _ _ _)

namespace Settled
variable (c : Settled l σ v)
include c

theorem sub (i : Tendsto φ atTop atTop) : Settled (l ∘ φ) σ v := ⟨c.cold,c.start.comp i⟩

theorem path (i : Tendsto r atTop (𝓝 x)) :
    Tendsto (fun n => (l n).path (r n)) atTop (𝓝 (limitPath v x)) := by
  refine (limitPath_d v).limit regular (Eventually.of_forall fun n => (l n).path_d) ?_ i
  simp only [Launch.path_start,limitPath,ice,travel_zero]
  exact c.start

theorem bound (T : ℝ) (H : Input → ℝ)
    (h : ∀ x, 0≤x → ContinuousAt H (limitPath v x)) :
    ∃ C>0, ∀ᶠ n in atTop, ∀ t∈Icc 0 T, |H ((l n).path t)|≤C := by
  have e : ContinuousOn (fun x => H (limitPath v x)) (Icc 0 T) :=
    fun x i => ((h x i.1).comp (limitPath_d v).cont.continuousAt).continuousWithinAt
  obtain ⟨L,w⟩ := isCompact_Icc.exists_bound_of_continuousOn e
  have u : Fading (fun n t => H ((l n).path t)-H (limitPath v t)) := by
    intro φ a r _ x b i
    have k := (h x b).tendsto.comp ((c.sub a.tendsto_atTop).path i)
    have j := ((h x b).comp (limitPath_d v).cont.continuousAt).tendsto.comp i
    simpa only [Function.comp_apply,sub_self] using k.sub j
  refine ⟨|L|+1,by positivity,?_⟩
  filter_upwards [u.small T zero_lt_one] with n y t i
  have a := w t i
  rw [Real.norm_eq_abs] at a
  linarith only [a,y t i,le_abs_self L,abs_sub_abs_le_abs_sub
    (H ((l n).path t)) (H (limitPath v t))]

end Settled
end Cubic

end

/-! ## A common bound on the height and phase at each fixed starting point -/

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {v : Vector4} {σ τ q x y a t b S T K C ε : ℝ}
variable {d r s A B : ℕ → ℝ} {l m : ℕ → Launch} {φ : ℕ → ℕ}
variable {F G : ℕ → ℝ → ℝ}

namespace Settled
variable (c : Settled l σ v)
include c

theorem velocity_bound (T : ℝ) :
    ∃ C>0, ∀ᶠ n in atTop, ∀ t∈Icc 0 T, |velocity ((l n).curve t)|≤C := by
  apply c.bound T (fun z => velocity z.2.2)
  intro t i
  exact ContinuousAt.comp (x:=limitPath v t) (f:=fun z : Input => z.2.2)
    (Smooth.speed (c.cold.pos i)).continuousAt
    (continuous_snd.comp continuous_snd).continuousAt

theorem phase_bound (f : Active l σ F) (u : 0≤S) :
    ∃ C>0, ∀ᶠ n in atTop, |F n S-crest|≤C := by
  obtain ⟨L,g,a⟩ := c.velocity_bound S
  have k := c.cold.pos (t:=0) le_rfl
  have i : Tendsto (fun n => (l n).curve 0) atTop (𝓝 (ice v 0)) :=
    (c.path (tendsto_const_nhds (x:=0))).snd_nhds.snd_nhds
  have j := (f.zero k i).sub_const crest
  refine ⟨|first σ (ice v 0)-crest|+1+L*S,by positivity,?_⟩
  filter_upwards [a,f S,j.abs.eventually_lt_const
    (by linarith : |first σ (ice v 0)-crest|< |first σ (ice v 0)-crest|+1)] with n b e w
  have d := Ray.travel (f:=F n) (C:=L) u (fun t h => ⟨_,e.derivative _ h,b t h⟩)
  linarith only [abs_sub_le (F n S) (F n 0) crest,d,w]

theorem root_bound (S : ℝ) :
    ∃ C>0, ∀ᶠ n in atTop, root ((l n).curve S)^3≤C := by
  have j : Tendsto (fun n => root ((l n).curve S)^3) atTop (𝓝 (root (ice v S)^3)) :=
    (root_c.tendsto (ice v S) |>.comp (c.path (tendsto_const_nhds (x:=S))).snd_nhds.snd_nhds).pow 3
  exact ⟨|root (ice v S)^3|+1,by positivity,j.eventually_le_const
    (by linarith only [le_abs_self (root (ice v S)^3)])⟩

end Settled
end Cubic

end

/-! ## The bounded launch data follow from the radial comparison -/

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {v : Vector4} {σ τ q x y a t b S T K C ε : ℝ}
variable {d r s A B : ℕ → ℝ} {l m : ℕ → Launch} {φ : ℕ → ℕ}
variable {F G : ℕ → ℝ → ℝ}

open Passage Passage.Compare
variable {R : ℕ → ℝ} {w z : Family} {β U : ℝ}

structure Calibrated (R : ℕ → ℝ) (w : Family) (σ : ℝ) (v : Vector4) (β : ℝ) : Prop where
  limit : Settled (launch R w) σ v
  real : Tendsto w.a atTop (𝓝 1)
  power : Tendsto (fun n => (launch R w n).P) atTop (𝓝 1)
  pitch : Tendsto (respeed R w.b) atTop (𝓝 β)

theorem calibrate (p : Aligned d R w z σ q β U K) :
    ∃ v, Companion d (launch R w) (launch R z) σ v ∧
      Calibrated R w σ v β ∧ Calibrated R z σ v β := by
  obtain ⟨v,i,_⟩ := p.left.at_exit
  have h : Companion d (launch R w) (launch R z) σ v :=
    ⟨⟨p.left.sign,q,i⟩,input_variation p i⟩
  have a := launch_power p.radii
  exact ⟨v,h,⟨h.left,p.speeds.speed.left,a.left,p.speeds.scaled.left⟩,
    ⟨h.right,p.speeds.speed.right,a.right,p.speeds.scaled.right⟩⟩

theorem Calibrated.ready (c : Calibrated R w σ v β) (f : Active (launch R w) σ F) (k : 0≤S) :
    Ready R w S F := by
  obtain ⟨M,p,h⟩ := c.limit.root_bound S
  obtain ⟨L,_,u⟩ := c.limit.phase_bound f k
  let D := max M (max L (|β|+1))
  have a : M≤D := le_max_left ..
  have b : L≤D := (le_max_left ..).trans (le_max_right ..)
  have z : |β|<D := (lt_add_one _).trans_le ((le_max_right ..).trans (le_max_right ..))
  refine ⟨D,?_⟩
  filter_upwards [h,u,c.real.eventually_const_lt (by norm_num : (1:ℝ)/2<1),
    c.power.eventually_const_lt (by norm_num : (1:ℝ)/2<1),
    c.pitch.abs.eventually_lt_const z] with n i j g l m
  exact ⟨p.trans_le a,i.trans a,j.trans b,g.le,l.le,m.le⟩

end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Settled.path
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Settled.bound
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Settled.phase_bound
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Settled.root_bound
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.calibrate
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Calibrated.ready
