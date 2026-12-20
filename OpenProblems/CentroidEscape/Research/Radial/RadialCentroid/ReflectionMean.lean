import SolitonClassification.Transverse.SignedShape

/-! # An exact arclength centroid identity from the reversing symmetry -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray.Centroid
variable {L q c : ℝ} (p : Trip L q c) (f : Series L q c)

/-- Vector arclength mean. The shooting solution already has unit speed. -/
def bar : ℂ := (∫ s in (0:ℝ)..p.length, p.z.x.X s) / (p.length : ℂ)

def ordinate (s : ℝ) := (p.z.x.X s).im

def halfMean := (∫ s in (0:ℝ)..p.half, ordinate p s) / p.half

theorem contX : Continuous p.z.x.X :=
  continuous_iff_continuousAt.mpr fun s => (p.z.x.dX s).continuousAt

theorem contY : Continuous (ordinate p) := Complex.continuous_im.comp (contX p)

theorem ordinate_mean : (∫ s in (0:ℝ)..p.length, ordinate p s) / p.length = halfMean p := by
  have h : (∫ s in (0:ℝ)..p.half, ordinate p s) =
      ∫ s in p.half..p.length, ordinate p s := by
    have k (s : ℝ) : ordinate p (p.length-s) = ordinate p s := by
      simp [ordinate,(p.mirror s).2.1]
    have v := intervalIntegral.integral_comp_sub_left (a:=0) (b:=p.half) (ordinate p) p.length
    simpa only [k,show p.length-p.half=p.half by unfold Trip.length; ring,sub_zero] using v
  unfold halfMean
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((contY p).intervalIntegrable 0 p.half) ((contY p).intervalIntegrable _ p.length), ← h]
  have l := p.half_pos
  unfold Trip.length
  field_simp
  ring

theorem bar_eq : bar p = (halfMean p : ℂ) * Complex.I := by
  have i := (contX p).intervalIntegrable 0 p.length (μ := volume)
  have h : (∫ s in (0:ℝ)..p.length, (p.z.x.X s).re) = 0 := by
    have k (s : ℝ) : (p.z.x.X (p.length-s)).re = -(p.z.x.X s).re := by
      simp [(p.mirror s).2.1]
    have v := intervalIntegral.integral_comp_sub_left (a:=0) (b:=p.length)
      (fun s => (p.z.x.X s).re) p.length
    simp only [sub_self,sub_zero,k,intervalIntegral.integral_neg] at v
    linarith
  have u := Complex.reCLM.intervalIntegral_comp_comm i
  have v := Complex.imCLM.intervalIntegral_comp_comm i
  change (∫ s in (0:ℝ)..p.length, (p.z.x.X s).re) = _ at u
  change (∫ s in (0:ℝ)..p.length, ordinate p s) = _ at v
  apply Complex.ext
  · simp [bar,Complex.div_ofReal_re,← show (∫ s in (0:ℝ)..p.length, (p.z.x.X s).re) =
        (∫ s in (0:ℝ)..p.length, p.z.x.X s).re from u,h]
  · simp only [bar,Complex.div_ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_im,Complex.ofReal_re,mul_zero,mul_one,add_zero]
    exact (congrArg (· / p.length) v.symm).trans (ordinate_mean p)

end Ray.Centroid

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Centroid.ordinate_mean
#print axioms ClosedSimilarity.Limits.Ray.Centroid.bar_eq
