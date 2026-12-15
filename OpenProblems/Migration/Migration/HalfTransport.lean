import Migration.HalfLower

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Square

theorem coefficients {r : ℝ} {f q : ℝ → ℝ} (t : Panel.Template r q)
    (sf : ContDiff ℝ ∞ f) (pf : Function.Periodic f period) (hr : 0 < r) (ru : r ≤ 300)
    (gap : ∀ x, |iteratedDeriv 1 f x - iteratedDeriv 1 q x| ≤ r/40000)
    (top : ∀ x, |iteratedDeriv 3 f x| ≤ 12*r^3) : Coefficients r f := by
  have hd (y : ℝ) : |rootJet r f 1 y - rootJet r q 1 y| ≤ 1/40000 := by
    rw [rootJet,rootJet,pow_one,← sub_div,abs_div,abs_of_pos hr,div_le_iff₀ hr]
    linarith only [gap y]
  have hj (y : ℝ) : |rootJet r f 3 y| ≤ 12 := by
    rw [rootJet,abs_div,abs_of_pos (pow_pos hr 3),div_le_iff₀ (pow_pos hr 3)]
    exact top y
  have he (y : ℝ) : |rootJet r f 2 y - rootJet r q 2 y| ≤ 3/100 := by
    have diff (u : ℝ) : |rootJet r f 3 u - rootJet r q 3 u| ≤ 15 :=
      (abs_sub ..).trans ((add_le_add (hj u) (t.jet u)).trans_eq (by norm_num))
    exact (root_interpolate sf t.smooth hr (by norm_num : (0:ℝ) < 1/500) hd diff y).trans (by norm_num)
  have hv (y : ℝ) : |rootJet r f 1 y| ≤ 2 := by
    have a := abs_le.mp (hd y)
    have b := abs_le.mp (t.bend y)
    exact abs_le.mpr ⟨by linarith only [a.1,b.1],by linarith only [a.2,b.2]⟩
  have hw (y : ℝ) : |rootJet r f 2 y| ≤ 2 := by
    have a := abs_le.mp (he y)
    have b := abs_le.mp (t.slope y)
    exact abs_le.mpr ⟨by linarith only [a.1,b.1],by linarith only [a.2,b.2]⟩
  have hu' (x : ℝ) : |scalarU f x/r^3| ≤ 21 := by
    have a := abs_le.mp (transport_gap sf pf t.smooth t.per hr (by norm_num : (19:ℝ)/10 ≤ 2)
      hv t.bend hw t.slope hj t.jet hd he x)
    have b := abs_le.mp (t.drift x)
    exact abs_le.mpr ⟨by linarith only [a.1,b.1,ru],by linarith only [a.2,b.2,ru]⟩
  refine ⟨?_,?_,top,?_⟩
  · intro x
    have h := hv x
    rwa [rootJet,pow_one,abs_div,abs_of_pos hr,div_le_iff₀ hr] at h
  · intro x
    have h := hw x
    rwa [rootJet,abs_div,abs_of_pos (pow_pos hr 2),div_le_iff₀ (pow_pos hr 2)] at h
  · intro x
    have h := hu' x
    rwa [abs_div,abs_of_pos (pow_pos hr 3),div_le_iff₀ (pow_pos hr 3)] at h

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.coefficients
