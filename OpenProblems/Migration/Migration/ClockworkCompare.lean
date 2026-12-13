import Migration.ClockworkLength
import Migration.ClockworkCost

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace Panel

open Evolution HeightWeight

variable {P : Panel} {E d : ℝ}

/-- A length monitored at a fixed remaining time T can be compared across
any subinterval of launch parameters. No control at its endpoints is used. -/
theorem Paid.partial_length (paid : P.Paid E d) (clock : P.Clock)
    {l b T : ℝ} (hl : 0 ≤ l) (hb : b ≤ P.S) (lb : l ≤ b)
    (t0 : 0 ≤ T) (start : T ≤ P.t l)
    (w : ∀ a ∈ Ioo l b, Windows (P.orbit a) (P.t a) E) :
    |P.measureAt b T - P.measureAt l T| ≤ 400*d := by
  obtain ⟨L,cl,dl,nn,src,cost⟩ := paid.path
  have all := P.monotone clock
  have sub : Icc l b ⊆ Icc (0:ℝ) P.S := Icc_subset_Icc hl hb
  have ins : Ioo l b ⊆ Ioo (0:ℝ) P.S := Ioo_subset_Ioo hl hb
  have mono : MonotoneOn L (Icc 0 P.S) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) cl
    · rw [interior_Icc]
      exact fun a h => (dl a h).differentiableWithinAt
    rwa [interior_Icc]
  have delta : L b-L l ≤ d :=
    (sub_le_sub (mono (sub (right_mem_Icc.mpr lb)) P.final_mem hb)
      (mono P.start (sub (left_mem_Icc.mpr lb)) hl)).trans cost
  have on (a : ℝ) (ha : a ∈ Icc l b) : T ≤ P.t a :=
    start.trans (all.monotoneOn (sub (left_mem_Icc.mpr lb)) (sub ha) ha.1)
  let M := fun a => moment 0 (P.orbit a (P.t a-T))
  have cm : ContinuousOn M (Icc l b) := P.measure_interval on
  have sides (r : ℝ) (hr : |r| ≤ 1) :
      r*(M b-M l) ≤ 400*d := by
    let U := fun a => 400*L a-r*M a
    have cc : ContinuousOn U (Icc l b) :=
      (continuousOn_const.mul (cl.mono sub)).sub (continuousOn_const.mul cm)
    have du (a : ℝ) (ha : a ∈ Ioo l b) : ∃ y : ℝ, 0 ≤ y ∧ HasDerivAt U y a := by
      have i := ins ha
      have h : T < P.t a := start.trans_lt (all (sub (left_mem_Icc.mpr lb))
        (sub (Ioo_subset_Icc_self ha)) ha.1)
      have m := (partial_mass i t0 h.le (w a ha)).trans (src a i)
      obtain ⟨z,hz,az⟩ := P.length_slope paid.1 i T h (nn a i) m
      refine ⟨_,?_,((dl a i).hasDerivAt.const_mul 400).sub (hz.const_mul r)⟩
      have v : r*z ≤ |z| := (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hr)
      exact sub_nonneg.mpr (v.trans az)
    have inc : MonotoneOn U (Icc l b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ..) cc
      · rw [interior_Icc]
        intro a ha
        obtain ⟨_,_,t⟩ := du a ha
        exact t.differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro a ha
        obtain ⟨_,z,t⟩ := du a ha
        rwa [t.deriv]
    have p := inc (left_mem_Icc.mpr lb) (right_mem_Icc.mpr lb) lb
    unfold U at p
    linarith only [p,delta]
  rw [P.measureAt_eq b (on b (right_mem_Icc.mpr lb)),P.measureAt_eq l start,abs_le]
  change -(400*d) ≤ M b - M l ∧ M b - M l ≤ 400*d
  constructor
  · linarith only [sides (-1) (by norm_num)]
  · simpa using sides 1 (by norm_num)

end Panel


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Paid.partial_length
