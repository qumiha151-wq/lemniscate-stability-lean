import LengthGrowth.TwoEnds.TestSectors

/-! # The evolution in the original unknown with the time weight removed -/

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

variable (c : Chart (farL a.w + J) η) (b : Chart (farEven a.w + K) η)

theorem center_weak (g : WholeLoad) : WholeWeak (fun t => spaceMap c b g t 0)
    (fun t => rateMap c b g t + η • spaceMap c b g t 0) := by
  let f := loadOdd g
  let j := loadEven g
  have h := (c.eq f).weak
  have k := (b.eq j).weak
  refine reconstruct_weak ?_ ?_
    ((Edge.readJet domain 0).comp_memLp' (Lp.memLp (c.P f)))
    ((Edge.readJet evenDomain 0).comp_memLp' (Lp.memLp (b.P j)))
    (rate_mem η (c.P f) (c.Q f)) (rate_mem η (b.P j) (b.Q j)) h k
  · filter_upwards [spaceMap_ae c b g] with t ht
    rw [ht,reconstructed_zero]
    rfl
  · filter_upwards [spaceMap_ae c b g,rateMap_ae c b g] with t ht hq
    rw [ht,hq,reconstructed_zero,rateFn,rateFn,sectors_sum]

theorem center_physical (g : WholeLoad) :
    WholeWeak (fun t => unshift η (spaceMap c b g) t 0) (unshift η (rateMap c b g)) :=
  unweight_weak η _ (fun t => spaceMap c b g t 0) (Lp.memLp (rateMap c b g))
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => Whole) 0).comp_memLp'
      (Lp.memLp (spaceMap c b g))) (center_weak c b g)

theorem physical_rhs (M : ArmModel a) (h : CenterPair a J K) {g : WholeLoad}
    (hg : ∀ᵐ t ∂half, RealLine (g t)) :
    ∀ᵐ t ∂half, unshift η (rateMap c b g) t = Real.exp (-η*t) • g t +
      M.eval (unshift η (spaceMap c b g) t) := by
  filter_upwards [center_rhs c b M h hg] with t ht
  unfold unshift
  rw [ht.1,smul_add,eval_smul]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.center_weak
#print axioms LengthGrowth.TwoEnds.center_physical
#print axioms LengthGrowth.TwoEnds.physical_rhs
