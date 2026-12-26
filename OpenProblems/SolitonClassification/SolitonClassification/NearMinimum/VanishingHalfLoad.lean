import SolitonClassification.NearMinimum.RegularIntervals

/-! # Simultaneous charts and the vanishing tangential load at their endpoint -/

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

open Excess
open Ray (endTime)
open Radial (family stars run clockScaled clockPhase)
variable {P : ℕ → Profile} {y u j f r : ℕ → ℝ} {Y W : ℝ → ℂ} {v w : Vector4}
variable {N : ℕ → ℕ} {e σ τ q S T S' T' t s : ℝ} {i : e^2=1}

open Spiral.Frame
variable {C H M x z : ℝ} {φ : ℕ → ℕ} {Z : ℕ → Layer}
variable {R : ℕ → ℝ} {B L : ℝ}


def atEdge (P : ℕ → Profile) (y : ℕ → ℝ) (e : ℝ) (u : ℕ → ℝ) (σ S T : ℝ)
    (N : ℕ → ℕ) (n : ℕ) :=
  (launch (stars N) (family P y e u) n).curve (gridAt P y e u σ S T n (edge (stars N n)))

theorem Approach.zero_load (a : Approach P y e u σ S T N)
    (d : Radial.Selected P Y W y i f v σ q u) (h : Tendsto (stars N) atTop atTop) :
    Tendsto (fun n => lengthSq (atEdge P y e u σ S T N n)) atTop (𝓝 0) := by
  have k := (d.center.short.norm_load i ⟨cpos.le,cend.le⟩).comp (tendsto_id.prodMk a.back)
  have j := ((Radial.equivalent d.center i d.approach).pow 6).mul k
  have g := γ_pos
  rw [Ray.center,mul_one_div,div_self g.ne',sub_self,zero_pow (by norm_num),mul_zero] at j
  apply j.congr'
  filter_upwards [d.far.eventually_ge_atTop 0,h.eventually_gt_atTop 0] with n l m
  rw [atEdge,(placed i l m).sample,lengthSq_scale]
  rfl

theorem Wing.zero_W (a : Wing P y e u σ S T N) (d : Radial.Selected P Y W y i f v σ q u)
    (h : Tendsto (stars N) atTop atTop) :
    Tendsto (fun n => (observed (stars N) (family P y e u) σ (gridAt P y e u σ S T) n).W
      (edge (stars N n))) atTop (𝓝 0) := by
  obtain ⟨M,H,_,_,_,b⟩ := a.control
  have k := (a.zero_load d h).sqrt
  rw [Real.sqrt_zero] at k
  refine squeeze_zero_norm' ?_ k
  filter_upwards [a.inside,b,(edge_long h).eventually_gt_atTop 0] with n j p m
  have g : 0<mag (atEdge P y e u σ S T N n) := (p.fast.chart m j).mag
  change ‖-along (atEdge P y e u σ S T N n)‖≤_
  apply Real.le_sqrt_of_sq_le
  rw [norm_neg,Real.norm_eq_abs,sq_abs,←norm_sq g]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Cubic

end

/-! ## Both ends have compatible inverse charts up to the same physical point -/

section
open Spiral PhaseOrder
namespace Cubic

open Excess
open Ray (endTime)
open Radial (family stars run clockScaled clockPhase)
variable {P : ℕ → Profile} {y u j f r : ℕ → ℝ} {Y W : ℝ → ℂ} {v w : Vector4}
variable {N : ℕ → ℕ} {e σ τ q S T S' T' t s : ℝ} {i : e^2=1}

open Spiral.Frame
variable {C H M x z : ℝ} {φ : ℕ → ℕ} {Z : ℕ → Layer}
variable {R : ℕ → ℝ} {B L : ℝ}


theorem paired_wings (d : Radial.CutPair P Y W y f r v w σ τ q u j)
    (m : ∀ᶠ n in atTop, (P n).a^2+(P n).b^2=1)
    (k : ∀ᶠ n in atTop, Radial.labels P u j n=N n) :
    ∃ T S S', Wing P y 1 u σ S T N ∧ Wing P y (-1) j τ S' T N ∧
      Tendsto (stars N) atTop atTop ∧
      Matches (edge ∘ stars N) (ratio (stars N) (family P y 1 u))
        (ratio (stars N) (family P y (-1) j)) (family P y 1 u).angle (family P y (-1) j).angle
        (observed (stars N) (family P y 1 u) σ (gridAt P y 1 u σ S T))
        (observed (stars N) (family P y (-1) j) τ (gridAt P y (-1) j τ S' T)) := by
  have a : Tendsto (stars N) atTop atTop :=
    d.higher.congr' (k.mono fun _ i => congrArg Radial.star i)
  have b : Tendsto (fun n => Wave.target (N n)/(D*(P n).A)^2) atTop (𝓝 (2*Radial.massStar)) :=
    d.total.congr' (k.mono fun _ i => by rw [i])
  obtain ⟨T,l,h⟩ := exists_between cend
  obtain ⟨S,p⟩ := ArcBand.wing d.left l h a b m
  obtain ⟨S',w⟩ := ArcBand.wing d.right l h a b m
  refine ⟨T,S,S',p,w,a,actual p.toApproach w.toApproach ?_ a⟩
  filter_upwards [d.label,k] with n s h
  rwa [←h]

end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Approach.zero_load
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Wing.zero_W
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.paired_wings
