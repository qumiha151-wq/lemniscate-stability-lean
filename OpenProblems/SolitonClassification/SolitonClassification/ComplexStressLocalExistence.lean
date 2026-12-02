import SolitonClassification.ComplexStressLift
import SolitonClassification.ComplexStressTrajectory
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set Metric Filter
open scoped Topology
namespace ClosedSimilarity.ComplexStress

def existenceRadius (a b : ℂ) (B : ℝ) : ℝ := 1/(2*(mass (stressTensor a b)*(1+B)^2))

theorem existenceRadius_pos (a b : ℂ) {B : ℝ} (hb : 0≤B) : 0<existenceRadius a b B := by
  unfold existenceRadius
  have := mass_pos (stressTensor a b)
  positivity

/-- For every complex initial state of norm at most B, solve the original
stress system throughout a disk of radius depending only on a, b and B. -/
theorem stress_holomorphic_disk_zero (a b : ℂ) {B : ℝ} (hb : 0≤B)
    (u : State) (hu : ‖u‖≤B) : ∃Y : ℂ→State,Y 0=u ∧
      AnalyticOnNhd ℂ Y (ball 0 (existenceRadius a b B)) ∧
      ∀z∈ball (0:ℂ) (existenceRadius a b B),HasDerivAt Y (field a b (Y z)) z := by
  let D:=ball (0:ℂ) (existenceRadius a b B)
  let Q:=trajectory (stressTensor a b) (liftState u)
  have zero : Q 0=liftState u := trajectory_zero _ _
  have pM : 0<(1+B)^2 := by positivity
  have cd (z : ℂ) (hz : z∈D) (i : Fin 6) : HasDerivAt (fun w=>Q w i)
      (![Q z 1*Q z 5,Q z 2*Q z 5-(1/2)*Q z 0*Q z 4,Q z 0*Q z 3-b*Q z 5*Q z 5,
          a*Q z 5*Q z 5-Q z 0*Q z 2,2*Q z 0*Q z 1,0] i) z := by
    rw [←stress_tensor_apply]
    exact trajectory_component_derivative _ _ pM (init_bound u hb hu) (by simpa [D,existenceRadius] using hz) i
  have base : (0:ℂ)∈D := mem_ball_self (existenceRadius_pos _ _ hb)
  have connected : IsPreconnected D := (convex_ball _ _).isPreconnected
  have unitD (z : ℂ) (hz : z∈D) : Q z 5=1 := by
    have dc (w : ℂ) (hw : w∈D) : HasDerivAt (fun s=>Q s 5) 0 w := cd w hw 5
    have e := isOpen_ball.is_const_of_deriv_eq_zero connected
      (fun w hw=>(dc w hw).differentiableAt.differentiableWithinAt)
      (fun w hw=>(dc w hw).deriv) hz base
    simpa [zero,liftState] using e
  have dk (z : ℂ) (hz : z∈D) : HasDerivAt (fun s=>Q s 0) (Q z 1) z := by
    have h : HasDerivAt (fun s=>Q s 0) (Q z 1*Q z 5) z := cd z hz 0
    simpa only [unitD z hz,mul_one] using h
  have sq (z : ℂ) (hz : z∈D) : Q z 4=(Q z 0)^2 := by
    have d4 (w : ℂ) (hw : w∈D) : HasDerivAt (fun s=>Q s 4) (2*Q w 0*Q w 1) w := cd w hw 4
    have d2 (w : ℂ) (hw : w∈D) : HasDerivAt (fun s=>(Q s 0)^2) (2*Q w 0*Q w 1) w := by
      simpa [Pi.pow_def] using (dk w hw).pow 2
    exact isOpen_ball.eqOn_of_deriv_eq connected
      (fun w hw=>(d4 w hw).differentiableAt.differentiableWithinAt)
      (fun w hw=>(d2 w hw).differentiableAt.differentiableWithinAt)
      (fun w hw=>(d4 w hw).deriv.trans (d2 w hw).deriv.symm) base (by rw [zero];rfl) hz
  let Y:=fun z=>projectState (Q z)
  have derivY (z : ℂ) (hz : z∈D) : HasDerivAt Y (field a b (Y z)) z := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact dk z hz
    · change HasDerivAt (fun w=>Q w 1) (Q z 2-(Q z 0)^3/2) z
      have h : HasDerivAt (fun w=>Q w 1) (Q z 2*Q z 5-(1/2)*Q z 0*Q z 4) z := cd z hz 1
      rw [unitD z hz,sq z hz,mul_one] at h
      exact h.congr_deriv (by ring)
    · change HasDerivAt (fun w=>Q w 2) (Q z 0*Q z 3-b) z
      have h : HasDerivAt (fun w=>Q w 2) (Q z 0*Q z 3-b*Q z 5*Q z 5) z := cd z hz 2
      simpa only [unitD z hz,mul_one] using h
    · change HasDerivAt (fun w=>Q w 3) (a-Q z 0*Q z 2) z
      have h : HasDerivAt (fun w=>Q w 3) (a*Q z 5*Q z 5-Q z 0*Q z 2) z := cd z hz 3
      simpa only [unitD z hz,mul_one] using h
  refine ⟨Y,by simp [Y,zero],?_,derivY⟩
  intro z hz
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact (derivY w hw).differentiableAt

/-- Uniform local holomorphic existence at an arbitrary complex arclength. -/
theorem stress_holomorphic_disk (a b : ℂ) {B : ℝ} (hb : 0≤B) (x : ℂ)
    (u : State) (hu : ‖u‖≤B) : ∃Y : ℂ→State,Y x=u ∧
      AnalyticOnNhd ℂ Y (ball x (existenceRadius a b B)) ∧
      ∀z∈ball x (existenceRadius a b B),HasDerivAt Y (field a b (Y z)) z := by
  obtain ⟨Y,h0,an,de⟩:=stress_holomorphic_disk_zero a b hb u hu
  refine ⟨fun z=>Y (z-x),by simpa using h0,?_,?_⟩
  · intro z hz
    have near : z-x∈ball (0:ℂ) (existenceRadius a b B) := by simpa [mem_ball,dist_eq_norm] using hz
    exact (an (z-x) near).comp (f:=fun z:ℂ=>z-x) (by fun_prop)
  · intro z hz
    have near : z-x∈ball (0:ℂ) (existenceRadius a b B) := by simpa [mem_ball,dist_eq_norm] using hz
    have clock : HasDerivAt (fun t : ℂ=>t-x) 1 z := (hasDerivAt_id z).sub_const x
    simpa [Function.comp_def] using (de (z-x) near).scomp z clock

end ClosedSimilarity.ComplexStress
#print axioms ClosedSimilarity.ComplexStress.stress_holomorphic_disk

