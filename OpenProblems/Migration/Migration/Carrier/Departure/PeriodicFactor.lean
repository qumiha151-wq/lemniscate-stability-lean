import Migration.Carrier.Departure.SmoothBranch
import Migration.Carrier.Departure.SegmentDivision

/-! # Factoring a squared amplitude without losing smoothness or periodicity -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Departure

section
namespace Strip
variable {F G : Parameters → ℝ} {z : Parameters} {a x t : ℝ}

structure Regular (F : Parameters → ℝ) : Prop where
  smooth : ∀ z ∈ domain, ContDiffAt ℝ ∞ F z
  per : ∀ a ∈ band, Function.Periodic (fun x => F (a,x)) (2*π)

theorem mem (p : a ∈ band) (x : ℝ) : (a,x) ∈ domain := ⟨p,mem_univ _⟩
theorem center : (0:ℝ) ∈ band := by norm_num [band]

theorem segment_in (p : a ∈ band) (h : t ∈ Segment.unit) : t*a ∈ band := by
  apply abs_lt.mp
  rw [abs_mul,abs_of_nonneg h.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) h.2).trans_lt (abs_lt.mpr p)

variable (u : Regular F)
include u

theorem Regular.good (p : z ∈ domain) : Segment.Good F z :=
  fun _ h => u.smooth _ (mem (segment_in p.1 h) _)

theorem Regular.amplitude_d (p : z ∈ domain) :
    HasDerivAt (fun t => F (t,z.2)) (fderiv ℝ F z (1,0)) z.1 :=
  ((u.smooth z p).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))

theorem Regular.amp_period (p : a ∈ band) (x : ℝ) :
    fderiv ℝ F (a,x+2*π) (1,0) = fderiv ℝ F (a,x) (1,0) := by
  refine (u.amplitude_d (mem p _)).unique ?_
  apply (u.amplitude_d (mem p x)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds p] with r h
  exact u.per r h x

theorem Regular.quotient : Regular (Segment.quotient F) := by
  refine ⟨fun z p => (u.good p).smooth,fun a p x => ?_⟩
  simp only [Segment.quotient,Evolution.unitAvg_interval]
  apply intervalIntegral.integral_congr
  intro t h
  rw [uIcc_of_le zero_le_one] at h
  exact u.amp_period (segment_in p h) x

end Strip

end

/-! ## Divisibility by the square of an even parameter -/

section
namespace Strip
variable {F G : Parameters → ℝ} {z : Parameters} {a x t : ℝ}

def reduced (F : Parameters → ℝ) := Segment.quotient (Segment.quotient F)

theorem quotient_zero (u : Regular F) (e : ∀ a x, F (-a,x) = F (a,x)) (x : ℝ) :
    Segment.quotient F (0,x) = 0 := by
  have h := u.amplitude_d (mem center x)
  have d := h.comp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (show (0:ℝ) = -0 by simp)
  have p : fderiv ℝ F (0,x) (1,0) = 0 := by
    have v := h.unique
      (d.congr_of_eventuallyEq (Eventually.of_forall fun s => (e s x).symm))
    linarith
  simp [Segment.quotient,Evolution.unitAvg_interval,Segment.radial,p]

theorem square_factor (u : Regular F) (e : ∀ a x, F (-a,x) = F (a,x))
    (v : ∀ x, F (0,x) = 0) (p : z ∈ domain) : F z = z.1^2 * reduced F z := by
  have h := (u.good p).factor
  have r := (u.quotient.good p).factor
  rw [quotient_zero u e,sub_zero,smul_eq_mul] at r
  rw [v,sub_zero,smul_eq_mul,r,← mul_assoc,← pow_two] at h
  exact h

theorem Regular.reduced (u : Regular F) : Regular (reduced F) :=
  u.quotient.quotient

end Strip

end

/-! ## Differentiating the profile after extracting its exact quadratic factor -/

section
namespace Strip
variable {F G : Parameters → ℝ} {z : Parameters} {a x t : ℝ}

def dx (F : Parameters → ℝ) (z : Parameters) := fderiv ℝ F z (0,1)
def evolve (F : Parameters → ℝ) (z : Parameters) :=
  growth * F z + growth/2*z.1*fderiv ℝ F z (1,0)

variable (u : Regular F)
include u

theorem Regular.space (p : a ∈ band) (x : ℝ) :
    HasDerivAt (fun y => F (a,y)) (dx F (a,x)) x :=
  ((u.smooth _ (mem p x)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x a).prodMk (hasDerivAt_id' x))

theorem Regular.spaceRegular : Regular (dx F) := by
  refine ⟨fun z p => ((u.smooth z p).fderiv_right (m:=∞) (by simp)).clm_apply
    contDiffAt_const,?_⟩
  exact fun a p => Jet.periodic_d (u.space p) (u.per a p)

theorem Regular.timeRegular : Regular (evolve F) := by
  constructor
  · intro z p
    have h := u.smooth z p
    exact (contDiffAt_const.mul h).add ((contDiffAt_const.mul contDiffAt_fst).mul
      ((h.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const))
  intro a p x
  simp only [evolve,u.per a p x,u.amp_period p x]

theorem Regular.iter (D : (Parameters → ℝ) → Parameters → ℝ)
    (g : ∀ {f}, Regular f → Regular (D f)) (n : ℕ) : Regular (D^[n] F) := by
  induction n with
  | zero => exact u
  | succ i h =>
    rw [Function.iterate_succ_apply']
    exact g h

theorem Regular.mixed (i j : ℕ) : Regular (dx^[j] (evolve^[i] F)) :=
  (u.iter evolve Regular.timeRegular i).iter dx Regular.spaceRegular j

theorem Regular.uniform : ∃ K, 0 ≤ K ∧ ∀ a ∈ Icc (-(1/4:ℝ)) (1/4),
    ∀ x, |F (a,x)| ≤ K := by
  have h (a : ℝ) (e : a ∈ Icc (-(1/4:ℝ)) (1/4)) : a ∈ band :=
    ⟨lt_of_lt_of_le (by norm_num) e.1,lt_of_le_of_lt e.2 (by norm_num)⟩
  have c : ContinuousOn F (Icc (-(1/4:ℝ)) (1/4) ×ˢ Carrier.cell) :=
    fun z p => (u.smooth z (mem (h _ p.1) _)).continuousAt.continuousWithinAt
  obtain ⟨K,b⟩ := (isCompact_Icc.prod cell_compact).exists_bound_of_continuousOn c
  refine ⟨max K 0,le_max_right _ _,fun a p x => ?_⟩
  obtain ⟨y,v,e⟩ := (u.per a (h a p)).exists_mem_Ico period_pos x 0
  rw [zero_add] at v
  rw [e,← Real.norm_eq_abs]
  exact (b _ ⟨p,Ico_subset_Icc_self v⟩).trans (le_max_left _ _)

end Strip

end

end Departure

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Departure.Strip.Regular.quotient
#print axioms MigrationGeometry.Carrier.Departure.Strip.square_factor
#print axioms MigrationGeometry.Carrier.Departure.Strip.Regular.mixed
#print axioms MigrationGeometry.Carrier.Departure.Strip.Regular.uniform
