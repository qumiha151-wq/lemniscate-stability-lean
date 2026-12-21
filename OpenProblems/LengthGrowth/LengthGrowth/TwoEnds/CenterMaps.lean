import LengthGrowth.TwoEnds.CombineSpace

/-! # Bounded maps for the central time equation, its rate, and continuous low traces -/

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

def oddData : WholeLoad →L[ℝ] Forcing := loadOdd.restrictScalars ℝ
def evenData : WholeLoad →L[ℝ] Forcing := loadEven.restrictScalars ℝ

def spaceMap : WholeLoad →L[ℝ] Time LineJet :=
  ((mergeTime combineSpace).restrictScalars ℝ).comp
    ((c.P.comp oddData).prod (b.P.comp evenData))

def rateMap : WholeLoad →L[ℝ] Time Whole :=
  ((mergeTime sectors.toContinuousLinearMap).restrictScalars ℝ).comp
    ((c.Q.comp oddData).prod (b.Q.comp evenData))

def traceMap (t : ℝ) : WholeLoad →L[ℝ] LineLow :=
  (combineLow.restrictScalars ℝ).comp
    (((c.U t).comp oddData).prod ((b.U t).comp evenData))

theorem spaceMap_ae (g : WholeLoad) :
    ⇑(spaceMap c b g) =ᵐ[volume]
      fun t => reconstructed (c.P (loadOdd g) t) (b.P (loadEven g) t) :=
  mergeTime_ae combineSpace (c.P (loadOdd g)) (b.P (loadEven g))

theorem rateMap_ae (g : WholeLoad) :
    ⇑(rateMap c b g) =ᵐ[volume] fun t => sectors (c.Q (loadOdd g) t,b.Q (loadEven g) t) :=
  mergeTime_ae sectors.toContinuousLinearMap (c.Q (loadOdd g)) (b.Q (loadEven g))

theorem traceMap_continuous (g : WholeLoad) : Continuous (fun t => traceMap c b t g) :=
  combineLow.continuous.comp
    ((c.trace (loadOdd g)).1.prodMk (b.trace (loadEven g)).1)

theorem traceMap_ae (g : WholeLoad) :
    ∀ᵐ t ∂volume, ∀ i, traceMap c b t g i = spaceMap c b g t (lowIndex i) := by
  filter_upwards [(c.trace (loadOdd g)).2,(b.trace (loadEven g)).2,spaceMap_ae c b g]
    with t u v e
  intro i
  change combineLow (c.U t (loadOdd g),b.U t (loadEven g)) i = _
  have p : c.U t (loadOdd g) = lowJet (c.P (loadOdd g) t).val := funext u
  have q : b.U t (loadEven g) = lowJet (b.P (loadEven g) t).val := funext v
  rw [p,q,e]
  rfl

theorem traceMap_zero (g : WholeLoad) (t : ℝ) :
    traceMap c b t g 0 = sectors (c.U t (loadOdd g) 0,b.U t (loadEven g) 0) :=
  combineLow_zero _ _

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.spaceMap_ae
#print axioms LengthGrowth.TwoEnds.rateMap_ae
#print axioms LengthGrowth.TwoEnds.traceMap_continuous
#print axioms LengthGrowth.TwoEnds.traceMap_ae
