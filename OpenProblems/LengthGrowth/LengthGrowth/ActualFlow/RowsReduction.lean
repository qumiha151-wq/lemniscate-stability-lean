import LengthGrowth.ActualFlow.RowsSchur
import LengthGrowth.ActualFlow.RowsAnalytic
import LengthGrowth.ActualFlow.RowsProjection
import LengthGrowth.ActualFlow.RowsFar
noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows

set_option maxHeartbeats 900000

def region := {z : ℂ | -(1/4) < z.re}

theorem open_region : IsOpen region := isOpen_lt continuous_const Complex.continuous_re

theorem analytic_family {A : D →L[ℂ] H} {s : Set ℂ} (hs : IsOpen s)
    (h : ∀ z ∈ s, ∃ R : H →L[ℂ] D, Inverts (pencil A z) R) :
    ∃ S : ℂ → H →L[ℂ] D, AnalyticOnNhd ℂ S s ∧ ∀ z ∈ s, Inverts (pencil A z) (S z) := by
  classical
  let S := fun z => if hz : z ∈ s then (h z hz).choose else 0
  have he (z : ℂ) (hz : z ∈ s) : Inverts (pencil A z) (S z) := by
    simp only [S,dif_pos hz]
    exact (h z hz).choose_spec
  exact ⟨S,analytic_resolvent A s S hs (fun z hz => (he z hz).1) (fun z hz => (he z hz).2),he⟩

private theorem subtract_after {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F) (v : F) {z : ℂ} {f : ℂ → E}
    (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (fun w => v - L (f w)) z :=
  analyticAt_const.sub ((L.analyticAt _).comp hf)

theorem reduction_analytic {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {S : ℂ → H →L[ℂ] D} (hS : AnalyticOnNhd ℂ S region)
    (U : V →L[ℂ] H) (N : D →L[ℂ] V) :
    AnalyticOnNhd ℂ
      (fun z => LinearMap.det (ContinuousLinearMap.id ℂ V - N.comp ((S z).comp U)).toLinearMap)
      region := by
  let L := (ContinuousLinearMap.compL ℂ V D V N).comp
    ((ContinuousLinearMap.compL ℂ V H D).flip U)
  apply analytic_det (A := fun z => ContinuousLinearMap.id ℂ V - N.comp ((S z).comp U))
  intro z hz
  exact subtract_after (E := H →L[ℂ] D) (F := V →L[ℂ] V) L (ContinuousLinearMap.id ℂ V)
    (hS z hz)

/-- One finite-dimensional determinant on the entire open half-plane. -/
theorem one_determinant {K : D →L[ℂ] H} (hK : IsCompactOperator K) {w : ℝ}
    (hw : |w| ≤ 1/8) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f region ∧ ∀ z ∈ region,
      (∃ R : H →L[ℂ] D, Inverts (pencil (farL w + K) z) R) ↔ f z ≠ 0 := by
  obtain ⟨V,hV,U,N,he⟩ := small_remainder K hK
  let A := farL w + (K - U.comp N)
  have h (z : ℂ) (hz : z ∈ region) : ∃ R : H →L[ℂ] D, Inverts (pencil A z) R := by
    obtain ⟨R,hr,_⟩ := uniform_small (z:=z) (le_of_lt hz) hw he
    exact ⟨R,hr⟩
  obtain ⟨S,hS,hs⟩ := analytic_family open_region h
  refine ⟨_,reduction_analytic hS U N,fun z hz => ?_⟩
  have e : pencil (farL w + K) z = pencil A z - U.comp N := by
    unfold pencil A
    abel
  rw [e]
  exact schur _ _ (hs z hz) U N

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.one_determinant
