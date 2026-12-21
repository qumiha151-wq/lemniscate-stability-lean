import LengthGrowth.TwoEnds.RealSectors

/-! # Bounded pairing on time L2 and oriented integration of the reconstructed field -/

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

section
variable {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace ℂ V] [NormedSpace ℂ W]

def pairTime (V W : Type) [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace ℂ V] [NormedSpace ℂ W] :
    (Time V × Time W) →L[ℂ] Time (V × W) :=
  ((ContinuousLinearMap.inl ℂ V W).compLpL 2 volume).coprod
    ((ContinuousLinearMap.inr ℂ V W).compLpL 2 volume)

theorem pairTime_ae (p : Time V) (q : Time W) :
    ⇑(pairTime V W (p,q)) =ᵐ[volume] fun t => (p t,q t) := by
  let l := ContinuousLinearMap.inl ℂ V W
  let r := ContinuousLinearMap.inr ℂ V W
  change ⇑(l.compLp p + r.compLp q) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add (l.compLp p) (r.compLp q),l.coeFn_compLp p,r.coeFn_compLp q]
    with t a b c
  rw [a,Pi.add_apply,b,c]
  exact Prod.ext (add_zero _) (zero_add _)

omit [NormedSpace ℂ V] in
theorem time_interval {p : ℝ → V} (m : MemLp p 2 volume) (s t : ℝ) :
    IntervalIntegrable p volume s t :=
  ((m.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).intervalIntegrable

end

theorem sector_integral {f g : ℝ → H} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (s t : ℝ) :
    (∫ r in s..t, sectors (f r,g r)) = sectors ((∫ r in s..t, f r),(∫ r in s..t, g r)) := by
  have i : IntervalIntegrable (fun r => (f r,g r)) volume s t := by
    rw [intervalIntegrable_iff]
    exact Integrable.prodMk (intervalIntegrable_iff.mp (time_interval hf s t))
      (intervalIntegrable_iff.mp (time_interval hg s t))
  have p : (∫ r in s..t, (f r,g r)) = ((∫ r in s..t, f r),(∫ r in s..t, g r)) :=
    Prod.ext ((ContinuousLinearMap.fst ℂ H H).intervalIntegral_comp_comm i).symm
      ((ContinuousLinearMap.snd ℂ H H).intervalIntegral_comp_comm i).symm
  rw [← p]
  exact sectors.toContinuousLinearMap.intervalIntegral_comp_comm i

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.pairTime_ae
#print axioms LengthGrowth.TwoEnds.sector_integral
