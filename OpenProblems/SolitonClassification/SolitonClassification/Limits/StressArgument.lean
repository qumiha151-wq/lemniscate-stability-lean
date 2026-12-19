import SolitonClassification.Limits.SupportRotation
import SolitonClassification.Limits.ArcCorrector
import SolitonClassification.Limits.StressWindow

/-! # A continuous real argument for the direction of stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def spin (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)

theorem spin_c : Continuous spin := by unfold spin;fun_prop
theorem spin_unit (x : ℝ) : ‖spin x‖=1 := Complex.norm_exp_ofReal_mul_I _
theorem spin_zero : spin 0=1 := by simp [spin]
theorem spin_add (x y : ℝ) : spin (x+y)=spin x*spin y := by
  rw [spin,Complex.ofReal_add,add_mul,Complex.exp_add];rfl

theorem spin_eq (x : ℝ) : spin x=(cos x:ℂ)+(sin x:ℂ)*Complex.I := by
  rw [spin,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]

theorem Motion.argument (z : Motion) {t : ℝ} (h : 0<z.w t) :
    z.e t=spin (arcsin (z.v t))*z.T t := by
  have b := abs_le.mp (z.v_bound h)
  have e : cos (arcsin (z.v t))=z.m t^2 := by
    rw [cos_arcsin,show 1-z.v t^2=(z.m t^2)^2 by linarith [z.normalized h],
      Real.sqrt_sq (sq_nonneg _)]
  rw [z.frame h,spin_eq,e,sin_arcsin b.1 b.2,Complex.ofReal_pow]

namespace Profile
variable (p : Profile)

/-- The real lift is based at the physical tangent at arclength zero. -/
def heading (t : ℝ) :=
  cumulative p.c.k (p.arcAt t)+arcsin (p.slow.v t)

def totalTurn (u : ℝ) := ∫ s in (0:ℝ)..p.A*u, p.c.k s
def rotation := ∫ s in (0:ℝ)..p.c.period, p.c.k s

theorem curvature_cont : Continuous p.c.k :=
  continuous_iff_continuousAt.mpr fun s => (p.c.dk s).continuousAt

theorem heading_cont (h : ∀ t, 0<p.slow.w t) : Continuous p.heading := by
  have i : Continuous (cumulative p.c.k) :=
    continuous_iff_continuousAt.mpr fun s => (cumulative_d p.curvature_cont s).continuousAt
  have j : Continuous p.arcAt :=
    continuous_iff_continuousAt.mpr fun s => (p.arcAt_d s).continuousAt
  exact (i.comp j).add (continuous_arcsin.comp
    (p.slow.J_c.div p.slow.w_c (fun t => (h t).ne')))

theorem direction_eq {t : ℝ} (h : 0<p.slow.w t) :
    p.slow.e t=spin (p.heading t)*p.T 0 := by
  have k : p.slow.T t=spin (cumulative p.c.k (p.arcAt t))*p.T 0 :=
    p.c.lowBendingCurve.tangent_eq_exp_integral_curvature 0 _
  rw [p.slow.argument h,k,heading,spin_add];ring

theorem direction_sub {s t : ℝ} (i : 0<p.slow.w s) (j : 0<p.slow.w t) :
    p.slow.e t=spin (p.heading t-p.heading s)*p.slow.e s := by
  rw [p.direction_eq j,p.direction_eq i,←mul_assoc,←spin_add,sub_add_cancel]

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.heading_cont
#print axioms ClosedSimilarity.Limits.Profile.direction_sub
