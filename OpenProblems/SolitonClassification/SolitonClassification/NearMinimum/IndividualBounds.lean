import SolitonClassification.NearMinimum.ImpactControl

/-! # The single-wave estimates from bounded data at a fixed arclength -/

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

def waveLimit (M H C D : ℝ) :=
  max (max (ampLimit M D) (invLimit M H D)) (max M (impulseLimit M H C D))

theorem Stretch.region (h : Stretch M H l σ a b F) (p : Prepared D l a F)
    (g : Budget M C) (u : 1≤t) (i : raw t∈Ioo (F a) (F b)) (L : ℝ) :
    Region (waveLimit M H C D) l.k σ t (l.view σ L (inverse F a b)) := by
  have j := h.fast.chart (zero_lt_one.trans_le u) i
  obtain ⟨s,w⟩ := h.fast.rise.value (Ioo_subset_Icc_self i)
  have c := h.clear _ s
  obtain ⟨f,r⟩ := h.amplitudes p u s w
  obtain ⟨_,x,y,_,_⟩ :=
    force_bounds (by linarith only [h.size]) c.band.pos c.band.sq
  have m : M≤waveLimit M H C D := (le_max_left ..).trans (le_max_right ..)
  refine ⟨j.motion L,j.across L,f.trans ((le_max_left ..).trans (le_max_left ..)),
    r.trans ((le_max_right ..).trans (le_max_left ..)),?_,y.trans m,
    (h.offset_global p g s).trans ((le_max_right ..).trans (le_max_right ..)),?_⟩
  · exact (abs_neg _).le.trans (x.trans m)
  change (read l σ t (inverse F a b)).G≤_
  rw [j.G]
  exact (inv_anti₀ (by norm_num : (0:ℝ)<1/2) c.factor_bound.1).trans
    ((by norm_num : ((1:ℝ)/2)⁻¹≤2).trans (h.size.trans m))

end Cubic

end

/-! ## Individual control up to the actual half phase from bounded data at the start -/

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


theorem raw_grow (u : 0≤s) (p : s≤t) : raw s≤raw t :=
  add_le_add_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ u p 3) (by positivity)) _

theorem raw_far : Tendsto raw atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have r : Tendsto (fun t : ℝ => t^3/√2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3≠0)).atTop_div_const (by positivity)
  filter_upwards [r.eventually_ge_atTop (b-crest)] with t k
  exact sub_le_iff_le_add.mp k

def Ready (R : ℕ → ℝ) (w : Passage.Family) (S : ℝ) (F : ℕ → ℝ → ℝ) :=
  ∃ C, ∀ᶠ n in atTop, Prepared C (launch R w n) S (F n)

theorem Wing.band (a : Wing P y e u σ S T N)
    (g : Ready (stars N) (family P y e u) S (phaseAt P y e u σ)) :
    Banded (rate ∘ stars N) (edge ∘ stars N) σ
      (observed (stars N) (family P y e u) σ (gridAt P y e u σ S T)) := by
  obtain ⟨M,H,m,_,_,l⟩ := a.control
  obtain ⟨C,c⟩ := budgets m
  obtain ⟨K,d⟩ := g
  refine ⟨waveLimit M H C K,?_⟩
  filter_upwards [eventually_ge_atTop 1,raw_far.eventually_gt_atTop (K+crest)] with s b p
  filter_upwards [a.inside,l,d] with n j h z
  intro t i
  apply h.region z c (b.trans i.1) _ (edge (stars N n))
  constructor
  · exact ((sub_le_iff_le_add.mp (abs_le.mp z.phase).2).trans_lt p).trans_le
      (raw_grow (zero_le_one.trans b) i.1)
  exact (raw_grow (zero_le_one.trans (b.trans i.1)) i.2).trans_lt j.2

theorem Wing.whole (a : Wing P y e u σ S T N) (d : Radial.Selected P Y W y i f v σ q u)
    (h : Tendsto (stars N) atTop atTop)
    (g : Ready (stars N) (family P y e u) S (phaseAt P y e u σ)) :
    Whole (stars N) (family P y e u) σ (gridAt P y e u σ S T) :=
  ⟨a.band g,a.zero_W d h⟩

end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Stretch.region
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Wing.band
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Wing.whole
