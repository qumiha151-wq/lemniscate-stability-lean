import SolitonClassification.ContinuationRealTrace
import SolitonClassification.NoClosedTranslators
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
open Complex ComplexConjugate Set Filter Metric
open scoped Topology
namespace ClosedSimilarity.ClosedUnitFrenetCurve

private def frenetMode (c : ClosedUnitFrenetCurve) (j : ℂ) (s : ℝ) : ℂ :=
  (c.tx s:ℂ) + j*(c.ty s:ℂ)

/-- The initial complex unit tangent measured in the chosen real direction. -/
def projectionPhase (c : ClosedUnitFrenetCurve) (t u v : ℝ) : ℂ :=
  ((u:ℂ)-I*(v:ℂ))*frenetMode c I t

private theorem frenetMode_deriv (c : ClosedUnitFrenetCurve) {j : ℂ} (hj : j^2 = -1) (s : ℝ) :
    HasDerivAt (frenetMode c j) (j*(c.k s:ℂ)*frenetMode c j s) s := by
  apply ((c.dtx s).ofReal_comp.add ((c.dty s).ofReal_comp.const_mul j)).congr_deriv
  dsimp [frenetMode]
  push_cast
  linear_combination -(c.k s:ℂ)*(c.ty s:ℂ)*hj

private theorem frenetMode_real_germ (c : ClosedUnitFrenetCurve) (t : ℝ) {θ : ℂ → ℂ} {j : ℂ}
    (hj : j^2 = -1) (zero : θ (t:ℂ) = 0)
    (der : ∀ᶠ s : ℝ in 𝓝 t, HasDerivAt (fun h : ℝ => θ (h:ℂ)) (c.k s:ℂ) s) :
    (fun s => frenetMode c j t * exp (j * θ (s:ℂ))) =ᶠ[𝓝 t] frenetMode c j := by
  let h := fun s : ℝ => exp ((-j)*θ (s:ℂ))*frenetMode c j s
  have dz : ∀ᶠ s in 𝓝 t, HasDerivAt h 0 s := by
    filter_upwards [der] with s hs
    apply (((hs.const_mul (-j)).cexp).mul (frenetMode_deriv c hj s)).congr_deriv
    ring
  obtain ⟨r,rp,cap⟩ := Metric.eventually_nhds_iff.mp dz
  have ct {s : ℝ} (hs : s∈ball t r) : h s = h t :=
    isOpen_ball.is_const_of_deriv_eq_zero isPreconnected_ball
      (fun y hy => (cap hy).differentiableAt.differentiableWithinAt)
      (fun _ hy => (cap hy).deriv) hs (mem_ball_self rp)
  have near : ∀ᶠ s in 𝓝 t, s∈ball t r := ball_mem_nhds t rp
  filter_upwards [near] with s hs
  have key := ct hs
  dsimp [h] at key
  rw [zero,mul_zero,Complex.exp_zero,one_mul] at key
  rw [←key,mul_right_comm,←Complex.exp_add]
  simp

theorem projectionPhase_norm (c : ClosedUnitFrenetCurve) (t u v : ℝ) (unit : u^2+v^2=1) :
    ‖projectionPhase c t u v‖ = 1 := by
  have unitNorm (x y : ℝ) (one : x^2+y^2=1) : ‖(x:ℂ)+I*(y:ℂ)‖=1 := by
    have eq := Complex.sq_norm ((x:ℂ)+I*(y:ℂ))
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im] at eq
    nlinarith [norm_nonneg ((x:ℂ)+I*(y:ℂ))]
  have one := unitNorm u (-v) (by nlinarith)
  have mag : ‖(u:ℂ)-I*(v:ℂ)‖=1 := by simpa [sub_eq_add_neg] using one
  simp [projectionPhase,frenetMode,mag,unitNorm _ _ (c.unit t)]

/-- The trace of any real directional unit-tangent projection determines a
sum of the two holomorphic exponential modes on the entire disk. -/
theorem tangent_projection_holomorphic_formula (c : ClosedUnitFrenetCurve) (t u v : ℝ) {R : ℝ}
    (rp : 0 < R) {θ f G : ℂ → ℂ} (hol : AnalyticOnNhd ℂ G (ball (t:ℂ) R))
    (hθ : AnalyticOnNhd ℂ θ (ball (t:ℂ) R))
    (der : ∀ z ∈ ball (t:ℂ) R, HasDerivAt θ (f z) z) (zero : θ (t:ℂ) = 0)
    (trace : (fun s : ℝ => f (s:ℂ)) =ᶠ[𝓝 t] fun s => (c.k s:ℂ))
    (project : (fun s : ℝ => G (s:ℂ)) =ᶠ[𝓝 t] fun s => ((u*c.tx s+v*c.ty s : ℝ):ℂ)) :
    EqOn (fun z => 2*G z) (fun z => projectionPhase c t u v * exp (I*θ z) +
      conj (projectionPhase c t u v)*exp ((-I)*θ z)) (ball (t:ℂ) R) := by
  let A := projectionPhase c t u v
  have inBall : ∀ᶠ s:ℝ in 𝓝 t, (s:ℂ)∈ball (t:ℂ) R :=
    continuous_ofReal.continuousAt (ball_mem_nhds _ rp)
  have kd : ∀ᶠ s : ℝ in 𝓝 t, HasDerivAt (fun h : ℝ => θ (h:ℂ)) (c.k s:ℂ) s := by
    filter_upwards [inBall,trace] with s hs he
    rw [←he]
    exact (der _ hs).comp_ofReal
  have pos := frenetMode_real_germ c t I_sq zero kd
  have neg := frenetMode_real_germ c t (j := -I) (by simp) zero kd
  have bar : conj A = ((u:ℂ)+I*(v:ℂ))*frenetMode c (-I) t := by
    simp [A,projectionPhase,frenetMode]
  have along : ∀ᶠ s:ℝ in 𝓝 t, 2*G (s:ℂ) = A*exp (I*θ (s:ℂ)) + conj A*exp ((-I)*θ (s:ℂ)) := by
    filter_upwards [project,pos,neg] with s hg hp hn
    rw [hg,bar]
    change _ = (((u:ℂ)-I*(v:ℂ))*frenetMode c I t)*_ +
      (((u:ℂ)+I*(v:ℂ))*frenetMode c (-I) t)*_
    rw [mul_assoc,mul_assoc,hp,hn]
    unfold frenetMode
    push_cast
    linear_combination 2*(v:ℂ)*(c.ty s:ℂ)*Complex.I_sq
  have al : AnalyticOnNhd ℂ (fun z => 2*G z) (ball (t:ℂ) R) :=
    fun z hz => analyticAt_const.mul (hol z hz)
  have ar : AnalyticOnNhd ℂ (fun z => A*exp (I*θ z) + conj A*exp ((-I)*θ z))
      (ball (t:ℂ) R) := by
    intro z hz
    exact (analyticAt_const.mul (analyticAt_const.mul (hθ z hz)).cexp).add
      (analyticAt_const.mul (analyticAt_const.mul (hθ z hz)).cexp)
  apply al.eqOn_of_preconnected_of_frequently_eq ar isPreconnected_ball (mem_ball_self rp)
  by_contra! no
  obtain ⟨s,neq,eq⟩ := (((CurvatureContinuation.real_axis_punctured t).eventually no).and
    (along.filter_mono nhdsWithin_le_nhds)).exists
  exact neq eq

private theorem component_norm_le {P Q g : ℂ} (prod : P*Q=1) (sum : P+Q=2*g) :
    ‖P‖ ≤ 2*‖g‖+1 := by
  by_cases hp : ‖P‖ ≤ 1
  · linarith [norm_nonneg g]
  have hq : ‖Q‖ ≤ 1 := by
    have h := congrArg norm prod
    rw [norm_mul,norm_one] at h
    by_contra! bad
    nlinarith [mul_lt_mul_of_pos_right (lt_of_not_ge hp) (zero_lt_one.trans bad)]
  calc
    ‖P‖ = ‖P+Q-Q‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖P+Q‖+‖Q‖ := norm_sub_le _ _
    _ ≤ _ := by rw [sum,norm_mul]; norm_num; linarith

/-- Each exponential factor of the complex tangent has size at most 2M+1
wherever the directional projection has size at most M. -/
theorem projection_exponential_bounds {A θ g : ℂ} {M : ℝ} (unit : ‖A‖=1)
    (formula : 2*g = A*exp (I*θ)+conj A*exp ((-I)*θ)) (cap : ‖g‖≤M) :
    ‖exp (I*θ)‖ ≤ 2*M+1 ∧ ‖exp ((-I)*θ)‖ ≤ 2*M+1 := by
  let P := A*exp (I*θ)
  let Q := conj A*exp ((-I)*θ)
  have prod : P*Q=1 := by
    change (A*exp (I*θ))*(conj A*exp ((-I)*θ))=1
    rw [mul_mul_mul_comm,Complex.mul_conj,←Complex.sq_norm,unit,←Complex.exp_add]
    simp
  have l := component_norm_le prod formula.symm
  have r := component_norm_le (P := Q) (Q := P) (g := g)
    (by rw [mul_comm]; exact prod) (by rw [add_comm]; exact formula.symm)
  dsimp [P,Q] at l r
  simp only [norm_mul,Complex.norm_conj,unit,one_mul] at l r
  constructor <;> linarith

theorem im_turn_le_of_projection_bound {A θ g : ℂ} {M : ℝ} (unit : ‖A‖=1)
    (formula : 2*g = A*exp (I*θ)+conj A*exp ((-I)*θ)) (cap : ‖g‖≤M) :
    |θ.im| ≤ Real.log (2*M+1) := by
  obtain ⟨p,n⟩ := projection_exponential_bounds unit formula cap
  have m : 0 ≤ M := (norm_nonneg g).trans cap
  have pos : 0 < 2*M+1 := by linarith
  rw [Complex.norm_exp] at p n
  apply abs_le.mpr
  constructor
  · have lower : -θ.im ≤ Real.log (2*M+1) :=
      (Real.le_log_iff_exp_le pos).mpr (by simpa using p)
    linarith
  · exact (Real.le_log_iff_exp_le pos).mpr (by simpa using n)

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.tangent_projection_holomorphic_formula
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.projectionPhase_norm
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.im_turn_le_of_projection_bound
