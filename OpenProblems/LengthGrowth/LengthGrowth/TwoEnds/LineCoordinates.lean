import LengthGrowth.TwoEnds.SmoothArms

/-! # A bounded linear identification of the forcing space with its two outward restrictions -/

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

abbrev Whole := Lp ℂ 2 (volume : Measure ℝ)

def flipL2 : Whole →ₗᵢ[ℂ] Whole :=
  Lp.compMeasurePreservingₗᵢ ℂ Neg.neg (Measure.measurePreserving_neg volume)

def splice : (H × H) →L[ℂ] Whole :=
  (zeroExtension ℂ).toContinuousLinearMap.coprod
    (flipL2.toContinuousLinearMap.comp (zeroExtension ℂ).toContinuousLinearMap)

theorem splice_ae (p : H × H) :
    ⇑(splice p) =ᵐ[volume] fun s => (Ioi 0).indicator ⇑p.1 s + (Ioi 0).indicator ⇑p.2 (-s) := by
  let z := zeroExtension ℂ
  have e (f : H) : ⇑(z f) =ᵐ[volume] (Ioi 0).indicator ⇑f :=
    ((memLp_indicator_iff_restrict measurableSet_Ioi).mpr (Lp.memLp f)).coeFn_toLp
  have n := Measure.measurePreserving_neg (volume : Measure ℝ)
  have k : ⇑(flipL2 (z p.2)) =ᵐ[volume] fun s => z p.2 (-s) :=
    Lp.coeFn_compMeasurePreserving _ n
  change ⇑(z p.1 + flipL2 (z p.2)) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add (z p.1) (flipL2 (z p.2)),e p.1,k,n.quasiMeasurePreserving.ae (e p.2)]
    with s a b c d
  exact a.trans (congrArg₂ (· + ·) b (c.trans d))

theorem splice_pos (p : H × H) : ⇑(splice p) =ᵐ[half] ⇑p.1 := by
  filter_upwards [ae_restrict_of_ae (splice_ae p),half_pos] with s hs h
  rw [hs,indicator_of_mem (mem_Ioi.mpr h),indicator_of_notMem
    (show -s ∉ Ioi 0 by simp; linarith),add_zero]

theorem splice_neg (p : H × H) : (fun s => splice p (-s)) =ᵐ[half] ⇑p.2 := by
  have b := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae (splice_ae p)
  filter_upwards [ae_restrict_of_ae b,half_pos] with s hs h
  change splice p (-s) = _ at hs
  rw [hs,neg_neg,indicator_of_mem (mem_Ioi.mpr h),indicator_of_notMem
    (show -s ∉ Ioi 0 by simp; linarith),zero_add]

theorem splice_bijective : Function.Bijective splice := by
  constructor
  · intro p q e
    apply Prod.ext
    · apply Lp.ext
      exact (splice_pos p).symm.trans (e.symm ▸ splice_pos q)
    · apply Lp.ext
      filter_upwards [splice_neg p,splice_neg q] with s a b
      rw [← a,e,b]
  · intro f
    let p := ((Lp.memLp f).restrict (Ioi 0)).toLp _
    let q := ((Lp.memLp (flipL2 f)).restrict (Ioi 0)).toLp _
    have a : ⇑p =ᵐ[half] ⇑f := MemLp.coeFn_toLp _
    have b : ⇑q =ᵐ[half] fun s => f (-s) :=
      (MemLp.coeFn_toLp _).trans (ae_restrict_of_ae
        (Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)))
    exact ⟨(p,q),Lp.ext (both_sides ((splice_pos _).trans a) ((splice_neg _).trans b))⟩

def lineCoordinates : (H × H) ≃L[ℂ] Whole :=
  ContinuousLinearEquiv.ofBijective splice
    (LinearMap.ker_eq_bot.mpr splice_bijective.1)
    (LinearMap.range_eq_top.mpr splice_bijective.2)

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.splice_pos
#print axioms LengthGrowth.TwoEnds.splice_neg
#print axioms LengthGrowth.TwoEnds.splice_bijective
#print axioms LengthGrowth.TwoEnds.lineCoordinates
