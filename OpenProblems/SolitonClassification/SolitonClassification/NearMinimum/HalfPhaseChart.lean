import SolitonClassification.NearMinimum.ArclengthPhase

/-! # A regular inverse and the common point of the two half phases -/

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

variable {l : Launch} {σ t a b x y T : ℝ} {F : ℝ → ℝ}

def pick (F : ℝ → ℝ) (a b : ℝ) := Function.invFunOn F (Icc a b)
def inverse (F : ℝ → ℝ) (a b t : ℝ) := pick F a b (raw t)

structure Rise (F : ℝ → ℝ) (a b : ℝ) : Prop where
  order : a≤b
  cont : ContinuousOn F (Icc a b)
  inc : StrictMonoOn F (Icc a b)

namespace Rise
variable (h : Rise F a b)
include h

theorem value (i : x∈Icc (F a) (F b)) :
    pick F a b x∈Icc a b ∧ F (pick F a b x)=x :=
  Function.invFunOn_pos (intermediate_value_Icc h.order h.cont i)

theorem inside (i : x∈Ioo (F a) (F b)) : pick F a b x∈Ioo a b := by
  obtain ⟨j,k⟩ := h.value (Ioo_subset_Icc_self i)
  exact ⟨(h.inc.lt_iff_lt (left_mem_Icc.mpr h.order) j).mp (k.symm ▸ i.1),
    (h.inc.lt_iff_lt j (right_mem_Icc.mpr h.order)).mp (k.symm ▸ i.2)⟩

theorem continuous (i : x∈Ioo (F a) (F b)) : ContinuousAt (pick F a b) x := by
  have u := Ioo_mem_nhds i.1 i.2
  have v := h.inside i
  obtain ⟨m,n⟩ := h.value (Ioo_subset_Icc_self i)
  rw [ContinuousAt,tendsto_order]
  constructor
  · intro y p
    by_cases j : y<a
    · filter_upwards [u] with z k
      exact j.trans (h.inside k).1
    have q : y∈Icc a b := ⟨le_of_not_gt j,p.le.trans v.2.le⟩
    have r := h.inc q m p
    rw [n] at r
    filter_upwards [u,Ioi_mem_nhds r] with z k e
    obtain ⟨s,t⟩ := h.value (Ioo_subset_Icc_self k)
    exact (h.inc.lt_iff_lt q s).mp (by rw [t];exact e)
  intro y p
  by_cases j : b<y
  · filter_upwards [u] with z k
    exact (h.inside k).2.trans j
  have q : y∈Icc a b := ⟨v.1.le.trans p.le,le_of_not_gt j⟩
  have r := h.inc m q p
  rw [n] at r
  filter_upwards [u,Iio_mem_nhds r] with z k e
  obtain ⟨s,t⟩ := h.value (Ioo_subset_Icc_self k)
  exact (h.inc.lt_iff_lt s q).mp (by rw [t];exact e)

theorem derivative (i : x∈Ioo (F a) (F b)) (u : HasDerivAt F y (pick F a b x))
    (k : y≠0) : HasDerivAt (pick F a b) y⁻¹ x := by
  apply HasDerivAt.of_local_left_inverse (h.continuous i) u k
  filter_upwards [Ioo_mem_nhds i.1 i.2] with z j
  exact (h.value (Ioo_subset_Icc_self j)).2

end Rise
end Cubic

end

/-! ## Positive phase speed gives a regular chart in cube-root time -/

section
open Spiral PhaseOrder
namespace Cubic

variable {l : Launch} {σ t a b x y T : ℝ} {F : ℝ → ℝ}

structure Fast (l : Launch) (σ a b : ℝ) (F : ℝ → ℝ) : Prop extends Lift l σ b F where
  nonneg : 0≤a
  order : a≤b
  speed : ∀ x∈Icc a b, 0<factor (l.curve x)

namespace Fast
variable (h : Fast l σ a b F)
include h

theorem expand (i : x∈Icc a b) : x∈Icc 0 b := ⟨h.nonneg.trans i.1,i.2⟩
theorem rate (i : x∈Icc a b) : 0<velocity (l.curve x) :=
  div_pos (mul_pos (Frame.positive (h.mag _ (h.expand i))) (h.speed _ i)) (by positivity)

theorem rise : Rise F a b := by
  have m : ContinuousOn F (Icc a b) :=
    fun _ i => (h.derivative _ (h.expand i)).continuousAt.continuousWithinAt
  refine ⟨h.order,m,strictMonoOn_of_deriv_pos (convex_Icc ..) m ?_⟩
  intro x j
  have i := interior_subset j
  rw [(h.derivative _ (h.expand i)).deriv]
  exact h.rate i

theorem chart (p : 0<t) (i : raw t∈Ioo (F a) (F b)) :
    Chart l σ t (inverse F a b) := by
  obtain ⟨m,k⟩ := h.rise.value (Ioo_subset_Icc_self i)
  have r := h.expand m
  refine ⟨p,h.real,h.unit,h.mag _ r,?_,?_,h.speed _ m,?_⟩
  · rw [inverse,h.head _ r,k,shape]
  · rw [inverse,h.tail _ r,k,slope]
  apply ((h.rise.derivative i (h.derivative _ r) (h.rate m).ne').comp t (raw_d t)).congr_deriv
  rw [inverse,div_eq_inv_mul (3*t^2/√2)]

end Fast
end Cubic

end

/-! ## Recover slow time and bracket the exact half-phase endpoint -/

section
open Spiral PhaseOrder
namespace Cubic

variable {l : Launch} {σ t b a : ℝ} {X : ℝ → ℝ} {v : Vector4}

open Passage
variable {e x y c r s : ℝ} {p : Profile}
open Excess hiding shrink
open Radial (lens base shrink)
variable {R u τ : ℝ} {l' : Launch} {X' : ℝ → ℝ}
open Radial (run site)
open Excess.Winding (clock)
variable {u' r' : ℝ}
variable {d T : ℝ}
variable {F : ℝ → ℝ} {b₀ b₁ : ℝ}
variable {n : ℕ} {S H : ℝ}

def grid (p : Profile) (e r u σ S T : ℝ) := inverse (phase p e r u σ) S (span p r u T)
def stop (p : Profile) (e r u σ S T : ℝ) (n : ℕ) :=
  tick p r u (grid p e r u σ S T (edge (Radial.star n)))

theorem span_inc (p : Profile) (i : 0≤r) (u : ℝ) : StrictMono (span p r u) := by
  intro s t j
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_right j u)
    (mul_pos D_pos p.Ap)) (Radial.shrink_pos i)

structure Port (p : Profile) (e r u σ S T : ℝ) : Prop where
  pos : 0≤r
  left : 0≤S
  up : Rise (phase p e r u σ) S (span p r u T)

namespace Port
variable (h : Port p e r u σ S T)
include h

theorem start : u≤tick p r u S :=
  (show tick p r u 0=u by simp [tick]).symm.le.trans ((tick_inc p h.pos u).monotone h.left)

theorem mem (g : s∈Icc (tick p r u S) T) : span p r u s∈Icc S (span p r u T) :=
  ⟨(span_tick p h.pos u S).symm.le.trans ((span_inc p h.pos u).monotone g.1),
    (span_inc p h.pos u).monotone g.2⟩

theorem hits (g : s∈Icc (tick p r u S) T) (a : Radial.clockPhase p e σ u s=Wave.target n/2) :
    stop p e r u σ S T n=s := by
  have b := h.mem g
  have k : phase p e r u σ (span p r u s)=raw (edge (Radial.star n)) := by
    rw [raw_edge,phase_span p h.pos,a]
  have j := Function.invFunOn_pos (show ∃ x∈Icc S (span p r u T),phase p e r u σ x=
    raw (edge (Radial.star n)) from ⟨_,b,k⟩)
  have e := h.up.inc.injOn j.1 b (j.2.trans k.symm)
  exact (congrArg (tick p r u) e).trans (tick_span p h.pos u s)

theorem interval (m : tick p r u S≤s) (l : t≤T)
    (a : Radial.clockPhase p e σ u s<Wave.target n/2)
    (b : Wave.target n/2<Radial.clockPhase p e σ u t) (v : s<t) :
    raw (edge (Radial.star n))∈Ioo (phase p e r u σ S) (phase p e r u σ (span p r u T)) ∧
    stop p e r u σ S T n∈Ioo s t := by
  have g := h.mem ⟨m,v.le.trans l⟩
  have f := h.mem ⟨m.trans v.le,l⟩
  have d : phase p e r u σ (span p r u s)<raw (edge (Radial.star n)) := by
    rw [phase_span p h.pos,raw_edge]
    exact add_lt_add_left a _
  have w : raw (edge (Radial.star n))<phase p e r u σ (span p r u t) := by
    rw [phase_span p h.pos,raw_edge]
    exact add_lt_add_left b _
  have j := h.up.inc.monotoneOn (left_mem_Icc.mpr h.up.order) g g.1
  have k := h.up.inc.monotoneOn f (right_mem_Icc.mpr h.up.order) f.2
  refine ⟨⟨j.trans_lt d,w.trans_le k⟩,?_⟩
  obtain ⟨x,y⟩ := h.up.value ⟨j.trans d.le,w.le.trans k⟩
  rw [←y] at d w
  have i := tick_inc p h.pos u
  exact ⟨(tick_span p h.pos u s).symm.le.trans_lt (i ((h.up.inc.lt_iff_lt g x).mp d)),
    (i ((h.up.inc.lt_iff_lt x f).mp w)).trans_le (tick_span p h.pos u t).le⟩

end Port
end Cubic

end

/-! ## The exact phase sum identifies the common physical point -/

section
open Spiral PhaseOrder
namespace Cubic

variable {l : Launch} {σ t b a : ℝ} {X : ℝ → ℝ} {v : Vector4}

open Passage
variable {e x y c r s : ℝ} {p : Profile}
open Excess hiding shrink
open Radial (lens base shrink)
variable {R u τ : ℝ} {l' : Launch} {X' : ℝ → ℝ}
open Radial (run site)
open Excess.Winding (clock)
variable {u' r' : ℝ}
variable {d T : ℝ}
variable {F : ℝ → ℝ} {b₀ b₁ : ℝ}
variable {n : ℕ} {S H : ℝ}

theorem stop_span (p : Profile) (i : 0≤r) (e u σ S T : ℝ) (n : ℕ) :
    grid p e r u σ S T (edge (Radial.star n)) =
    span p r u (stop p e r u σ S T n) := (span_tick p i _ _).symm

theorem Port.end_phase (h : Port p e r u σ S T)
    (k : raw (edge (Radial.star n))∈Ioo (phase p e r u σ S) (phase p e r u σ (span p r u T))) :
    Radial.clockPhase p e σ u (stop p e r u σ S T n)=Wave.target n/2 := by
  have x : phase p e r u σ (grid p e r u σ S T (edge (Radial.star n)))=
      raw (edge (Radial.star n)) := (h.up.value (Ioo_subset_Icc_self k)).2
  rw [stop_span p h.pos,phase_span p h.pos,raw_edge] at x
  exact add_right_cancel x

def mirror (t : ℝ) := 2*Ray.center-t

theorem reflect (t : ℝ) : parameter 1 (mirror t)=parameter (-1) t := by
  unfold mirror parameter
  linear_combination 2*center_eq

/-- Only one side needs an injective phase on the overlap. The sum of
the two lifted phases identifies the other side exactly. -/
theorem crossed (j : Wave.Label p.slow (parameter 1 u) (parameter (-1) u') σ τ n)
    (h : Port p 1 r u σ S T)
    (a : mirror t∈Icc (tick p r u S) T) (b : u'≤t)
    (g : Radial.clockPhase p (-1) τ u' t=Wave.target n/2) :
    parameter 1 (stop p 1 r u σ S T n)=parameter (-1) t := by
  have m : parameter 1 (mirror t)∈Icc (parameter 1 u) (parameter (-1) u') := by
    constructor
    · simp only [parameter,one_mul,sub_le_sub_iff_right]
      exact mul_le_mul_of_nonneg_left (h.start.trans a.1) D_pos.le
    rw [reflect]
    simp only [parameter,neg_one_mul,neg_le_neg_iff,sub_le_sub_iff_right]
    exact mul_le_mul_of_nonneg_left b D_pos.le
  have q := j.phase_sum m
  rw [reflect] at q
  have l : Radial.clockPhase p 1 σ u (mirror t)=Wave.target n/2 := by
    rw [Radial.clockPhase,reflect]
    unfold Radial.clockPhase at g
    linarith only [q,g]
  rw [h.hits a l,reflect]

end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Rise.derivative
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Fast.rise
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Fast.chart
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Port.hits
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Port.interval
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Port.end_phase
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.crossed
