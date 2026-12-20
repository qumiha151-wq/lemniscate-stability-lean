import SolitonClassification.Sheets.ProbeEndpoint

/-! # The longitudinal component of the short response is the explicit signed coefficient -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
theorem Windows.projection {θ : ℝ} {z : Frame} {J K : Window}
    (w : Windows θ z J K) :
    fderiv ℝ (longitudinalAt z.2) z (localDifference J K z)=coefficient θ z := by
  let c (n : ℕ) := (n:ℝ)
  have t : Tendsto c atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨x,u⟩ := probe_exists w.height w.first t
  obtain ⟨y,v⟩ := probe_exists w.height w.second t
  have j : ∀ᶠ r in 𝓝 ((0:Defects),z), J ((0,0,r.1),r.2)=K ((0,0,r.1),r.2) := by
    filter_upwards [Prepared.same_base w.zero w.height w.first,
      Prepared.same_base w.zero.next w.height w.second] with r a b
    exact a.trans b.symm
  have d := response_diff (LocalStep.smooth w.first) (LocalStep.smooth w.second) j t
    (tendsto_const_nhds (x:=(0:Defects))) (tendsto_const_nhds (x:=z))
  have l : Tendsto (fun n => c n^2 • (x n 1-y n 1)) atTop
      (𝓝 (response J (0:Defects) z-response K (0:Defects) z)) := by
    apply d.congr'
    filter_upwards [u.equation,v.equation] with n a b
    rw [a.2,b.2]
  have s := secant ((along_smooth z.2 w.height).hasStrictFDerivAt (by simp))
    u.ends v.ends l
  have k := tendsto_nhds_unique s (projection_limit w.height u v w.zero)
  rw [localDifference,map_smul,k,smul_eq_mul]
  ring

theorem Windows.nonzero {θ : ℝ} {z : Frame} {J K : Window}
    (w : Windows θ z J K) (a : z.1.1.2≠0) : localDifference J K z≠0 := by
  intro e
  have b := w.projection
  rw [e,map_zero] at b
  exact coefficient_ne w.zero w.height a b.symm
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Windows.projection
