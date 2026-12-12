import LengthGrowth.ActualFlow.ScaleSpatial
import LengthGrowth.ActualFlow.ScaleTime
import LengthGrowth.ActualFlow.ScaleJets

/-! Express the exact moving-interval problem as the reference operator
plus an explicit source depending just on the current length and slice.
The source has no time derivative of the unknowns. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching


def excess (a : Profile) (L b : ℝ) (v : ℝ → ℝ) :=
  truncated a (L+b) - a.k + physical (stretch L b) v

def restore (a : Profile) (L b : ℝ) (v : ℝ → ℝ) :=
  a.k + excess a L b v

def driftEnd (a : Profile) (L b : ℝ) (v : ℝ → ℝ) :=
  G (restore a L b v) (L+b)

def lengthRate (a : Profile) (L b : ℝ) (v : ℝ → ℝ) :=
  -driftEnd a L b v - a.w

def scaleGap (a : Profile) (L b : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  linearized a.k (physical (stretch L b) v) (stretch L b*x) - referenceOp a L v x

def scaleSource (a : Profile) (L b : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  let s := stretch L b*x
  let g := driftEnd a L b v
  linearized a.k (truncated a (L+b) - a.k) s + scaleGap a L b v x +
    bNonlin a.k (excess a L b v) s + g * rate (L+b) 1 (4*s) * (a.k s - 1) +
    endRate L b a.w g x * deriv v x

theorem restore_eq (a : Profile) (L b : ℝ) (v : ℝ → ℝ) :
    restore a L b v = truncated a (L+b) + physical (stretch L b) v := by
  unfold restore excess
  abel

theorem restore_pulled (a : Profile) (L b : ℝ → ℝ) (k : ℝ → ℝ → ℝ) {t : ℝ}
    (hL : 1 ≤ L t) (hb : |b t| ≤ 1/2) :
    restore a (L t) (b t) (pulled a L b k t) = k t := by
  funext s
  rw [restore_eq,Pi.add_apply,physical]
  simp only [pulled, mul_div_cancel₀ _ (stretch_pos hL hb).ne']
  ring

theorem pulled_restore (a : Profile) (L b : ℝ → ℝ) (u : ℝ → ℝ → ℝ) {t : ℝ}
    (hL : 1 ≤ L t) (hb : |b t| ≤ 1/2) :
    pulled a L b (fun r => restore a (L r) (b r) (u r)) t = u t := by
  funext x
  simp only [pulled,restore_eq,Pi.add_apply,physical,
    mul_div_cancel_left₀ _ (stretch_pos hL hb).ne',add_sub_cancel_left]

variable {a : Profile} {L b : ℝ} {v : ℝ → ℝ}

theorem excess_smooth (a : Profile) (L b : ℝ) (hv : ContDiff ℝ 4 v) :
    ContDiff ℝ 4 (excess a L b v) := by
  have ht : ContDiff ℝ 4 (truncated a (L+b)) :=
    contDiff_infty.mp (truncated_smooth a (L+b)) 4
  have hk : ContDiff ℝ 4 a.k := contDiff_infty.mp a.smooth.1 4
  exact (ht.sub hk).add (physical_smooth _ hv)

theorem excess_origin (a : Profile) (h : 1 ≤ L+b) (hv : v 0 = 0) :
    excess a L b v 0 = 0 := by
  simp [excess,truncated,physical,core_one h (show (0:ℝ) ≤ (L+b)/8 by linarith),hv]

theorem restore_expand (h : Matching.Front a) (hl : 1 ≤ L+b)
    (hv : ContDiff ℝ 4 v) (h₀ : v 0 = 0) (s : ℝ) :
    B (restore a L b v) s =
      linearized a.k (truncated a (L+b) - a.k) s +
      linearized a.k (physical (stretch L b) v) s +
      bNonlin a.k (excess a L b v) s := by
  have hk : ContDiff ℝ 4 a.k := contDiff_infty.mp a.smooth.1 4
  have ht : ContDiff ℝ 4 (truncated a (L+b)) :=
    contDiff_infty.mp (truncated_smooth a (L+b)) 4
  rw [restore,curvature_expand hk (excess_smooth a L b hv) (excess_origin a hl h₀),
    h.stationary,Pi.zero_apply,zero_add]
  have hg : ContDiff ℝ 4 (truncated a (L+b) - a.k) := ht.sub hk
  rw [excess,linearized_add a hg (physical_smooth _ hv)]

theorem source_identity (h : Matching.Front a) (hl : 1 ≤ L+b)
    (hv : ContDiff ℝ 4 v) (h₀ : v 0 = 0) (x : ℝ) :
    let s := stretch L b * x
    let g := driftEnd a L b v
    referenceOp a L v x + scaleSource a L b v x =
      B (restore a L b v) s + g * rate (L+b) 1 (4*s) * (a.k s - 1) +
      endRate L b a.w g x * deriv v x := by
  dsimp only [scaleSource,scaleGap]
  rw [restore_expand h hl hv h₀]
  ring


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.source_identity
#print axioms LengthGrowth.RotatingFront.Rows.Join.restore_pulled
#print axioms LengthGrowth.RotatingFront.Rows.Join.pulled_restore
