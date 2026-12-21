import LengthGrowth.TwoEnds.SectorCoordinates
import LengthGrowth.ActualFlow.EdgeFull

/-! # Arbitrary real whole-line forcing yields real loads in both sectors -/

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

def RealLine (f : Whole) : Prop :=
  ∀ᵐ s ∂volume, Complex.ofReal (f s).re = f s

theorem half_real {f : H} : realH f = f ↔ ∀ᵐ s ∂half, Complex.ofReal (f s).re = f s := by
  constructor
  · intro h
    have e := realH_ae f
    rw [h] at e
    exact e.symm
  · exact fun h => Lp.ext ((realH_ae f).trans h)

theorem splice_real_iff (p : H × H) :
    RealLine (splice p) ↔ realH p.1 = p.1 ∧ realH p.2 = p.2 := by
  rw [half_real,half_real]
  constructor
  · intro h
    constructor
    · filter_upwards [ae_restrict_of_ae h,splice_pos p] with s a b
      rwa [← b]
    · have k := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h
      filter_upwards [ae_restrict_of_ae k,splice_neg p] with s a b
      rwa [← b]
  · rintro ⟨u,v⟩
    apply both_sides
    · filter_upwards [u,splice_pos p] with s a b
      rwa [b]
    · filter_upwards [v,splice_neg p] with s a b
      rwa [b]

theorem sectors_real_iff (o e : H) : RealLine (sectors (o,e)) ↔ realH o = o ∧ realH e = e := by
  rw [sectors_apply,splice_real_iff]
  change realH (e+o) = e+o ∧ realH (e-o) = e-o ↔ _
  rw [map_add,map_sub]
  constructor
  · rintro ⟨u,v⟩
    have m : mix (realH o,realH e) = mix (o,e) := Prod.ext u v
    exact ⟨congrArg Prod.fst (mix.injective m),congrArg Prod.snd (mix.injective m)⟩
  · rintro ⟨u,v⟩
    rw [u,v]
    exact ⟨rfl,rfl⟩

abbrev WholeLoad := Lp Whole 2 half

def sectorOdd : Whole →L[ℂ] H := (ContinuousLinearMap.fst ℂ H H).comp sectors.symm.toContinuousLinearMap
def sectorEven : Whole →L[ℂ] H := (ContinuousLinearMap.snd ℂ H H).comp sectors.symm.toContinuousLinearMap
def loadOdd : WholeLoad →L[ℂ] Forcing := sectorOdd.compLpL 2 half
def loadEven : WholeLoad →L[ℂ] Forcing := sectorEven.compLpL 2 half

theorem loads_recover (g : WholeLoad) :
    ∀ᵐ t ∂half, sectors (loadOdd g t,loadEven g t) = g t := by
  filter_upwards [sectorOdd.coeFn_compLp g,sectorEven.coeFn_compLp g] with t a b
  change sectors (sectorOdd.compLp g t,sectorEven.compLp g t) = _
  rw [a,b]
  exact sectors.apply_symm_apply (g t)

theorem loads_real {g : WholeLoad} (hg : ∀ᵐ t ∂half, RealLine (g t)) :
    (∀ᵐ t ∂half, realH (loadOdd g t) = loadOdd g t) ∧
    (∀ᵐ t ∂half, realH (loadEven g t) = loadEven g t) := by
  rw [← Filter.eventually_and]
  filter_upwards [hg,loads_recover g] with t a b
  rwa [← sectors_real_iff,b]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.splice_real_iff
#print axioms LengthGrowth.TwoEnds.sectors_real_iff
#print axioms LengthGrowth.TwoEnds.loads_recover
#print axioms LengthGrowth.TwoEnds.loads_real
