import LengthGrowth.TwoEnds.EvenExterior

/-! # An analytic inverse on the open set of regular parameters for any fixed operator domain -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge

variable {w η : ℝ} {z : ℂ} {K : E →L[ℂ] H}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

theorem InvPair.eq {P : X →L[ℂ] H} {S T : H →L[ℂ] X}
    (a : InvPair P S) (b : InvPair P T) : S = T := by
  ext1 y
  have i : S (P (T y)) = T y := DFunLike.congr_fun a.2 (T y)
  have j : P (T y) = y := DFunLike.congr_fun b.1 y
  rwa [j] at i

theorem lin_analytic {A B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] {f : ℂ → A}
    (L : A →L[ℂ] B) (h : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun v => L (f v)) z := (L.analyticAt _).comp h

theorem inverse_family {s : Set ℂ} (o : IsOpen s)
    {P : ℂ → X →L[ℂ] H} (a : AnalyticOnNhd ℂ P s)
    (h : ∀ z ∈ s, ∃ R, InvPair (P z) R) :
    ∃ S : ℂ → H →L[ℂ] X, AnalyticOnNhd ℂ S s ∧ ∀ z ∈ s, InvPair (P z) (S z) := by
  classical
  let S := fun z => if i : z ∈ s then (h z i).choose else 0
  have b (z : ℂ) (i : z ∈ s) : InvPair (P z) (S z) := by
    rw [show S z = (h z i).choose by simp [S,i]]
    exact (h z i).choose_spec
  refine ⟨S,?_,b⟩
  intro z i
  let T := fun v => (P v).comp (S z)
  have d : AnalyticAt ℂ T z :=
    lin_analytic ((ContinuousLinearMap.compL ℂ H X H).flip (S z)) (a z i)
  have e : IsUnit (T z) := by rw [show T z = 1 from (b z i).1]; exact isUnit_one
  have q : AnalyticAt ℂ Ring.inverse (T z) := analyticOnNhd_inverse (T z) e
  have g : AnalyticAt ℂ (fun v => (S z).comp (Ring.inverse (T v))) z :=
    lin_analytic (ContinuousLinearMap.compL ℂ H H X (S z)) (q.comp d)
  apply g.congr
  have u : ∀ᶠ v in 𝓝 z, IsUnit (T v) := d.continuousAt (Units.isOpen.mem_nhds e)
  filter_upwards [o.mem_nhds i,u] with v j hv
  apply ContinuousLinearMap.ext
  intro y
  have t : P v (S z (Ring.inverse (T v) y)) = y :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel (T v) hv) y
  have r (x) : S v (P v x) = x := DFunLike.congr_fun (b v j).2 x
  exact (r _).symm.trans (congrArg (S v) t)

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.InvPair.eq
#print axioms LengthGrowth.TwoEnds.inverse_family
