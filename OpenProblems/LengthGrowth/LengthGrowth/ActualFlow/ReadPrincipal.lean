import LengthGrowth.ActualFlow.ReadLower
import LengthGrowth.ActualFlow.ReadGap

/-! The only term above second order in the source is a scalar multiple
of the fourth derivative. It is enough to substitute one measurable
representative, without differentiating an arbitrary representative. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

open scoped ContDiff
variable {a : Profile} {L b m : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}


def readGap (a : Profile) (L b : ℝ) (v : ℝ → ℝ) (x q : ℝ) :=
  let m := stretch L b
  readLinear a.k (physical m v) (m*x) -
    (readFar a.w v x + core L x * (readLinear a.k v x - readFar a.w v x)) -
    (m⁻¹^4 - 1) * q

theorem readGap_eq (a : Profile) {l z : ℝ} (h : 1 ≤ l) (hz : |z| ≤ 1/2)
    (v : ℝ → ℝ) (x : ℝ) :
    scaleGap a l z v x = readGap a l z v x (iteratedDeriv 4 v x) := by
  simp only [readGap,scaleGap,referenceOp,readFar,readLinear,
    physical_deriv_any (stretch_pos h hz)]
  ring

theorem read_cut_cont (a : Profile) (hl : Continuous L) (hL : ∀ t, 1 ≤ L t) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ => iteratedDeriv n (truncated a (L p.1) - a.k) p.2) := by
  have he (t x : ℝ) : iteratedDeriv n (truncated a (L t) - a.k) x =
      iteratedDeriv n (truncated a (L t)) x - iteratedDeriv n a.k x :=
    iteratedDeriv_sub (contDiff_infty.mp (truncated_smooth a (L t)) n).contDiffAt
      (contDiff_infty.mp a.smooth.1 n).contDiffAt
  simp only [he]
  exact (truncated_jet_cont a hl hL n).sub
    (((contDiff_infty.mp a.smooth.1 n).continuous_iteratedDeriv' n).comp continuous_snd)

theorem read_cut_linear (a : Profile) (hl : Continuous L) (hL : ∀ t, 1 ≤ L t) :
    Measurable (fun p : ℝ × ℝ => linearized a.k (truncated a (L p.1) - a.k) p.2) := by
  have h := (((ReadOne.cut a hl hL).sub (.profile a)).lower a).sub
    (read_cut_cont a hl hL 4).measurable
  change Measurable (fun p : ℝ × ℝ => readLinear a.k (truncated a (L p.1) - a.k) p.2 -
    iteratedDeriv 4 (truncated a (L p.1) - a.k) p.2) at h
  simpa only [readLinear,add_sub_cancel_right] using h

theorem readGap_meas (a : Profile) (hl : Continuous L) (hL : ∀ t, 1 ≤ L t)
    (hc : Continuous b) (hb : ∀ t, |b t| ≤ 1/2) (h : ReadOne u)
    (hq : Measurable (Function.uncurry v)) :
    Measurable (fun p : ℝ × ℝ => readGap a (L p.1) (b p.1) (u p.1) p.2 (v p.1 p.2)) := by
  let d (t : ℝ) := stretch (L t) (b t)
  have hd : Continuous d :=
    continuous_const.add (hc.div hl (fun t => by linarith [hL t]))
  have he := h.dilate hd (fun t => stretch_pos (hL t) (hb t))
  have hp : Continuous (fun z : ℝ × ℝ => d z.1) := hd.comp continuous_fst
  have hm : Continuous (fun z : ℝ × ℝ => (z.1,d z.1*z.2)) :=
    continuous_fst.prodMk (hp.mul continuous_snd)
  have hk := core_jet_cont hl hL 0
  simp only [iteratedDeriv_zero] at hk
  have hf := h.far a.w
  exact (((he.lower a).comp hm.measurable).sub
    (hf.add (hk.measurable.mul ((h.lower a).sub hf)))).sub
      (((hp.measurable.inv.pow_const 4).sub measurable_const).mul hq)


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.readGap_eq
#print axioms LengthGrowth.RotatingFront.Rows.Join.readGap_meas
