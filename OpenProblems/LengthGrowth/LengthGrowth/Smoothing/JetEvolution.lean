import LengthGrowth.Smoothing.Remainder

/-! # All orders of the material time equation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace LengthGrowth.Smoothing


variable {I : Set ℝ} (c : SmoothPeriodicImmersion I)

theorem jet_joint (i : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => jet (c.position z.1) i z.2) (I ×ˢ univ) := by
  induction i with
  | zero => exact c.curvature_joint_smooth
  | succ i ih => exact c.arcDerivative_joint_smooth (f:=fun t => jet (c.position t) i) ih

theorem jet_time (hf : c.IsNormalFEF) {t : ℝ} (ht : t∈I) (i : ℕ) (u : ℝ) :
    let g := c.regularPositionAt ht
    HasDerivAt (fun v => jet (c.position v) i u)
      (R i g u-fieldK (i+4) g u) t := by
  let g := c.regularPositionAt ht
  induction i generalizing u with
  | zero =>
    have d := c.intrinsic_bending_rate hf ht u
    exact d.congr_deriv (rate_base g u)
  | succ i ih =>
    have d := c.scalar_arc_time_commutator (f:=fun v => jet (c.position v) i)
      (jet_joint c i) ht u
    have k : (fun y => deriv (fun v => jet (c.position v) i y) t)=
        (R i-fieldK (i+4)) g := funext fun y => (ih y).deriv
    rw [k,(c.arcTurn_frameRate hf ht u).2] at d
    apply d.congr_deriv
    change D (R i-fieldK (i+4)) g u-curvature g.position u*force g.position u*fieldK (i+1) g u=
      R (i+1) g u-fieldK (i+1+4) g u
    rw [D_minus (remainder_form i) (Form.base (i+4)),D_field,R,←metric_eq g]
    simp only [Pi.sub_apply,Pi.mul_apply]
    ring

def mass (X : ℝ → ℂ) (P : ℝ) (i : ℕ) :=
  ∫ u in (0:ℝ)..P,jet X i u^2*speed X u

def rate (i : ℕ) : Scalar := fun g u =>
  2*fieldK i g u*(R i g u-fieldK (i+4) g u)+metric g u*fieldK i g u^2

def massRate (g : PeriodicRegularPosition) (i : ℕ) :=
  ∫ u in (0:ℝ)..g.period,rate i g u*speed g.position u

theorem mass_d (hf : c.IsNormalFEF) {t : ℝ} (ht : t∈I) (i : ℕ) :
    HasDerivAt (fun v => mass (c.position v) c.period i)
      (massRate (c.regularPositionAt ht) i) t := by
  let g := c.regularPositionAt ht
  have h := hasDerivAt_intervalIntegral_of_jointC1 (a:=0) (b:=c.period)
    (F:=fun v u => jet (c.position v) i u^2*speed (c.position v) u) c.time_open
    ((((jet_joint c i).pow 2).mul c.speed_joint_smooth).of_le (by simp)) ht
  apply h.congr_deriv
  apply intervalIntegral.integral_congr
  intro u _
  refine (((jet_time c hf ht i u).pow 2).mul (c.speed_time_hasDerivAt ht u)).deriv.trans ?_
  rw [(c.arcTurn_frameRate hf ht u).2]
  change (↑(2:ℕ)*fieldK i g u^(2-1)*(R i g u-fieldK (i+4) g u))*speed g.position u+
    fieldK i g u^2*(speed g.position u*(curvature g.position u*force g.position u))=
    rate i g u*speed g.position u
  rw [rate,←metric_eq]
  norm_num
  ring

end LengthGrowth.Smoothing

#print axioms LengthGrowth.Smoothing.jet_time
#print axioms LengthGrowth.Smoothing.mass_d
