import LengthGrowth.TwoEnds.CentralSolver

/-! # Compactness survives removal of finitely many continuous trace conditions -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

theorem compact_from_kernel
    {X V : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (p : X →L[ℂ] V) (T : X →L[ℂ] H)
    (h : IsCompactOperator (T.comp (LinearMap.ker p.toLinearMap).subtypeL)) :
    IsCompactOperator T := by
  let F := p.toLinearMap.range
  let P := p.rangeRestrict
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective _
    (LinearMap.range_rangeRestrict p.toLinearMap)
  let R : F →L[ℂ] X := r.toContinuousLinearMap
  have e (z : F) : P (R z) = z := DFunLike.congr_fun hr z
  let B := ContinuousLinearMap.id ℂ X - R.comp P
  have b (x : X) : B x ∈ LinearMap.ker p.toLinearMap := by
    change p (x - R (P x)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val (e (P x))).symm
  let Q := B.codRestrict _ b
  have c : IsCompactOperator (id : F → F) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr inferInstance
  have d := (h.comp_clm Q).add ((c.comp_clm P).clm_comp (T.comp R))
  have u : (fun x => T (B x) + T (R (P x))) = ⇑T := by
    funext x
    change T (x - R (P x)) + T (R (P x)) = T x
    rw [map_sub,sub_add_cancel]
  rw [← u]
  exact d

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.compact_from_kernel
