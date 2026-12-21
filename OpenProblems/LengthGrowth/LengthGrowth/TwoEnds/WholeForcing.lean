import LengthGrowth.TwoEnds.WholeTimeLaw

/-! # Exact forcing on the whole line for arbitrary real input -/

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

theorem center_spatial (g : WholeLoad) :
    ∀ᵐ t ∂volume, WholeH4 (fun i => ⇑(spaceMap c b g t i)) ∧
      ∀ i, RealLine (spaceMap c b g t i) := by
  filter_upwards [spaceMap_ae c b g,(c.eq (loadOdd g)).real,(b.eq (loadEven g)).real]
    with t e ho he
  rw [e]
  exact ⟨reconstructed_h4 _ _,reconstructed_real ho he⟩

theorem sector_add (p q u v : H) :
    sectors (p+u,q+v) = sectors (p,q) + sectors (u,v) := map_add sectors (p,q) (u,v)

theorem center_rhs (M : ArmModel a) (h : CenterPair a J K) {g : WholeLoad}
    (hg : ∀ᵐ t ∂half, RealLine (g t)) :
    ∀ᵐ t ∂half, rateMap c b g t = g t + M.eval (spaceMap c b g t) ∧
      RealLine (rateMap c b g t) := by
  obtain ⟨f₁,f₂⟩ := loads_real hg
  have i := c.real_input _ f₁
  have j := b.real_input _ f₂
  filter_upwards [ae_restrict_of_ae i.rhs,ae_restrict_of_ae j.rhs,
    ae_restrict_of_ae i.real,ae_restrict_of_ae j.real,
    ae_restrict_of_ae (spaceMap_ae c b g),ae_restrict_of_ae (rateMap_ae c b g),
    loads_recover g,half_pos,f₁,f₂] with t u v o e p q d l r s
  rw [p,q,reconstructed_eval M h,u,v,Edge.data,Edge.data,
    indicator_of_mem (mem_Ioi.mpr l),indicator_of_mem (mem_Ioi.mpr l)]
  constructor
  · rw [sector_add,d]
  · apply (sectors_real_iff _ _).mpr
    constructor
    · rw [map_add,r,real_linearization h.front h.odd,
        show realD (c.P (loadOdd g) t) = c.P (loadOdd g) t from Subtype.ext (funext o)]
    · rw [map_add,s,h.even.linear,
        show realE (b.P (loadEven g) t) = b.P (loadEven g) t from Subtype.ext (funext e)]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.center_spatial
#print axioms LengthGrowth.TwoEnds.center_rhs
