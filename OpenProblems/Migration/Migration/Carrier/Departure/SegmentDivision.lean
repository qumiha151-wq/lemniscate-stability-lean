import Migration.Carrier.Evolution.SmoothIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Smooth parameter division up to vanishing amplitude -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Departure

section
open Evolution
namespace Segment
variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : P × ℝ → E} {x : P}

abbrev unit := Icc (0:ℝ) 1

theorem tube (h : ∀ t ∈ unit, ContDiffAt ℝ 1 F (x,t)) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ unit, ContDiffAt ℝ 1 F (y,t) := by
  let A := {p | ContDiffAt ℝ 1 F p}
  have q : {x} ×ˢ unit ⊆ interior A := by
    rintro ⟨y,t⟩ ⟨r,k⟩
    have a : y = x := r
    subst y
    exact mem_interior_iff_mem_nhds.mpr ((h t k).eventually (by simp))
  obtain ⟨v,w,o,_,a,b,d⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior q
  filter_upwards [o.mem_nhds (a (mem_singleton _))] with y e t r
  change (y,t) ∈ A
  exact interior_subset (d (show (y,t) ∈ v ×ˢ w from ⟨e,b r⟩))

theorem param {p : P × ℝ} (h : ContDiffAt ℝ 1 F p) :
    ContinuousAt (paramD F) p := by
  have f := h.fderiv_right (m:=0) (by simp)
  exact f.continuousAt.clm_comp continuousAt_const

theorem param_deriv {t : ℝ} (h : ContDiffAt ℝ 1 F (x,t)) :
    HasFDerivAt (fun y => F (y,t)) (paramD F (x,t)) x := by
  have a := (hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const t x)
  exact (h.differentiableAt (by simp)).hasFDerivAt.comp x a

end Segment

end

/-! ## A smooth integral needs only smoothness along its segment -/

section
open Evolution
namespace Segment
variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : P × ℝ → E} {x : P}

variable [ProperSpace P]

theorem average_d (h : ∀ t ∈ unit, ContDiffAt ℝ 1 F (x,t)) :
    HasFDerivAt (unitAvg F) (unitAvg (paramD F) x) x := by
  obtain ⟨r,a,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (tube h)
  have d : ContinuousOn (paramD F) (Metric.closedBall x r ×ˢ unit) :=
    fun z p => (param (b p.1 z.2 p.2)).continuousWithinAt
  obtain ⟨C,j⟩ := ((isCompact_closedBall x r).prod isCompact_Icc).exists_bound_of_continuousOn d
  have c (y : P) (p : y ∈ Metric.closedBall x r) : ContinuousOn (fun t => F (y,t)) unit :=
    fun t u => ((b p t u).continuousAt.comp (x:=t) (f:=fun t => (y,t))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have e : ContinuousOn (fun t => paramD F (x,t)) unit :=
    fun t u => ((param (h t u)).comp (x:=t) (f:=fun t => (x,t))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun y t => F (y,t)) (F':=fun y t => paramD F (y,t))
    (bound:=fun _ => C) (μ:=volume.restrict unit) (Metric.closedBall_mem_nhds x a)
  · filter_upwards [Metric.closedBall_mem_nhds x a] with y v
    exact (c y v).aestronglyMeasurable measurableSet_Icc
  · exact (c x (Metric.mem_closedBall_self a.le)).integrableOn_Icc
  · exact e.aestronglyMeasurable measurableSet_Icc
  · exact (ae_restrict_mem measurableSet_Icc).mono fun t ht y hy => j (y,t) ⟨hy,ht⟩
  · exact integrable_const _
  exact (ae_restrict_mem measurableSet_Icc).mono fun t ht y hy => param_deriv (b hy t ht)

theorem average_smooth (h : ∀ t ∈ unit, ContDiffAt ℝ ∞ F (x,t)) :
    ContDiffAt ℝ ∞ (unitAvg F) x := by
  have a : ∀ t ∈ unit, ContDiffAt ℝ 1 F (x,t) := fun t p => (h t p).of_le (by simp)
  apply contDiffAt_infty.mpr
  intro k
  induction k generalizing E with
  | zero =>
    exact contDiffAt_zero.mpr ⟨_,tube a,fun _ p => (average_d p).continuousAt.continuousWithinAt⟩
  | succ k ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    have d : ∀ t ∈ unit, ContDiffAt ℝ ∞ (paramD F) (x,t) :=
      fun t p => ((h t p).fderiv_right (m:=∞) (by simp)).clm_comp contDiffAt_const
    refine ⟨unitAvg (paramD F),⟨_,tube a,fun _ p => average_d p⟩,?_⟩
    exact ih d (fun t p => (d t p).of_le (by simp))

end Segment

end

/-! ## Smooth division by one real coordinate, uniformly in the other parameters -/

section
open Evolution
namespace Segment
variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : P × ℝ → E} {x : P}
variable {G : ℝ × P → E} {y : ℝ × P}

def radial (G : ℝ × P → E) (p : (ℝ × P) × ℝ) :=
  fderiv ℝ G (p.2*p.1.1,p.1.2) ((1:ℝ),(0:P))

def quotient (G : ℝ × P → E) := unitAvg (radial G)

def Good (G : ℝ × P → E) (y : ℝ × P) :=
  ∀ t ∈ unit, ContDiffAt ℝ ∞ G (t*y.1,y.2)

theorem Good.radial_at (h : Good G y) (t : ℝ) (p : t ∈ unit) :
    ContDiffAt ℝ ∞ (radial G) (y,t) := by
  have a : ContDiffAt ℝ ∞ (fun z : (ℝ × P) × ℝ => (z.2*z.1.1,z.1.2)) (y,t) :=
    (contDiffAt_snd.mul contDiffAt_fst.fst).prodMk contDiffAt_fst.snd
  exact (((h t p).fderiv_right (m:=∞) (by simp)).comp (y,t) a).clm_apply contDiffAt_const

theorem Good.smooth [ProperSpace P] (h : Good G y) :
    ContDiffAt ℝ ∞ (quotient G) y := average_smooth h.radial_at

theorem Good.d (h : Good G y) (t : ℝ) (p : t ∈ unit) :
    HasDerivAt (fun s => G (s*y.1,y.2)) (y.1 • radial G (y,t)) t := by
  have e := ((hasDerivAt_id' t).mul_const y.1).prodMk (hasDerivAt_const t y.2)
  apply (((h t p).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t e).congr_deriv
  simp [radial,← map_smul,Prod.smul_mk]

theorem Good.factor [CompleteSpace E] (h : Good G y) :
    G y - G (0,y.2) = y.1 • quotient G y := by
  have s : ContinuousOn (fun t => radial G (y,t)) unit :=
    fun t p => ((h.radial_at t p).continuousAt.comp (x:=t) (f:=fun s => (y,s))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f:=fun t => G (t*y.1,y.2)) (f':=fun t => y.1 • radial G (y,t)) zero_le_one
    (fun t p => (h.d t p).continuousAt.continuousWithinAt)
    (fun t p => h.d t (Ioo_subset_Icc_self p))
    (ContinuousOn.intervalIntegrable
      (by rw [uIcc_of_le zero_le_one]; exact continuousOn_const.smul s))
  rw [intervalIntegral.integral_smul,one_mul,zero_mul,Prod.mk.eta] at v
  rw [quotient,unitAvg_interval,v]

end Segment

end

end Departure

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Departure.Segment.tube
#print axioms MigrationGeometry.Carrier.Departure.Segment.average_smooth
#print axioms MigrationGeometry.Carrier.Departure.Segment.Good.factor
#print axioms MigrationGeometry.Carrier.Departure.Segment.Good.smooth
