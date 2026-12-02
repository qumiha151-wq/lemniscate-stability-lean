import SolitonClassification.LocalTraceTaylorDisk
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Complex Set Filter Metric
open scoped Topology
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open CurvatureStrip

private theorem real_constant_germ {G : ℝ → ℂ} {t : ℝ}
    (d : ∀ᶠ x in 𝓝 t, HasDerivAt G 0 x) : ∀ᶠ x in 𝓝 t, G x = G t := by
  obtain ⟨r,rp,dr⟩ := Metric.eventually_nhds_iff.mp d
  filter_upwards [isOpen_ball.eventually_mem (mem_ball_self (x:=t) rp)] with x hx
  exact isOpen_ball.is_const_of_deriv_eq_zero isPreconnected_ball
    (fun s hs => (dr hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (dr hs).deriv) hx (mem_ball_self rp)

private def T (c : ClosedUnitFrenetCurve) (j : ℂ) (s : ℝ) : ℂ :=
  (c.tx s:ℂ) + j*(c.ty s:ℂ)

private theorem tangent_from_angle (c : ClosedUnitFrenetCurve) {t : ℝ} (j : ℂ)
    (hj : j^2 = -1) {θ : ℂ → ℂ} (zero : θ (t:ℂ) = 0)
    (d : ∀ᶠ (s:ℝ) in 𝓝 t, HasDerivAt (fun x : ℝ => θ (x:ℂ)) (c.k s:ℂ) s) :
    ∀ᶠ (s:ℝ) in 𝓝 t, T c j s = T c j t * exp (j * θ (s:ℂ)) := by
  have dt (s : ℝ) : HasDerivAt (T c j) (j*(c.k s:ℂ)*T c j s) s := by
    apply ((c.dtx s).ofReal_comp.add ((c.dty s).ofReal_comp.const_mul j)).congr_deriv
    dsimp [T]
    push_cast
    linear_combination -(c.k s:ℂ)*(c.ty s:ℂ)*hj
  let G := fun s : ℝ => T c j s * exp (-(j * θ (s:ℂ)))
  have dg : ∀ᶠ x in 𝓝 t, HasDerivAt G 0 x := by
    filter_upwards [d] with s ds
    apply ((dt s).mul ((ds.const_mul j).neg.cexp)).congr_deriv
    ring
  filter_upwards [real_constant_germ dg] with s eq
  have e := congrArg (fun w : ℂ => w * exp (j * θ (s:ℂ))) eq
  simpa [G,zero,mul_assoc,← Complex.exp_add] using e

/-- Complexifying signed curvature to a disk also complexifies every
Euclidean position projection there. The proof integrates the Frenet system;
no similarity hypothesis is needed. -/
theorem projection_disk_of_curvature (c : ClosedUnitFrenetCurve) (u v t : ℝ) {r : ℝ}
    (rp : 0 < r) (tr : RealDiskTrace c.k t r) :
    RealDiskTrace (fun s => u*c.x s+v*c.y s) t r := by
  obtain ⟨f,af,real⟩:=tr
  let D := ball (t:ℂ) r
  obtain ⟨θ,zero,dθ⟩ := af.differentiableOn.isExactOn_ball.with_val_at (t:ℂ) 0
  have near : ∀ᶠ (s:ℝ) in 𝓝 t, (s:ℂ) ∈ D :=
    Complex.continuous_ofReal.continuousAt.tendsto.eventually
      (isOpen_ball.eventually_mem (mem_ball_self rp))
  have dt : ∀ᶠ (s:ℝ) in 𝓝 t, HasDerivAt (fun x : ℝ => θ (x:ℂ)) (c.k s:ℂ) s := by
    filter_upwards [near,real] with s hs eq
    exact (dθ _ hs).comp_ofReal.congr_deriv eq
  let A := ((u:ℂ) - I*(v:ℂ))/2
  let B := ((u:ℂ) + I*(v:ℂ))/2
  let velocity := fun z => A*T c I t*exp (I*θ z) + B*T c (-I) t*exp (-I*θ z)
  have reg : DifferentiableOn ℂ velocity D := by
    intro z hz
    have d : DifferentiableAt ℂ θ z := (dθ z hz).differentiableAt
    exact (((d.const_mul I).cexp.const_mul (A*T c I t)).add
      ((d.const_mul (-I)).cexp.const_mul (B*T c (-I) t))).differentiableWithinAt
  let proj := fun s => u*c.x s + v*c.y s
  obtain ⟨g,init,dg⟩ := reg.isExactOn_ball.with_val_at (t:ℂ) ((proj t:ℝ):ℂ)
  have ag : AnalyticOnNhd ℂ g D := fun z hz =>
    Complex.analyticAt_iff_eventually_differentiableAt.mpr <|
      (isOpen_ball.eventually_mem hz).mono (fun w hw => (dg w hw).differentiableAt)
  have plus := tangent_from_angle c I Complex.I_sq zero dt
  have minus := tangent_from_angle c (-I) (by simp) zero dt
  have diff : ∀ᶠ s in 𝓝 t, HasDerivAt (fun x : ℝ => g (x:ℂ) - (proj x:ℂ)) 0 s := by
    filter_upwards [near,plus,minus] with s hs hp hm
    apply ((dg _ hs).comp_ofReal.sub (((c.dx s).const_mul u).add ((c.dy s).const_mul v)).ofReal_comp).congr_deriv
    change A*T c I t*exp (I*θ (s:ℂ)) + B*T c (-I) t*exp (-I*θ (s:ℂ)) - (↑(u*c.tx s + v*c.ty s):ℂ) = 0
    rw [mul_assoc A,mul_assoc B,← hp,← hm]
    dsimp only [A,B,T]
    push_cast
    linear_combination -(v:ℂ)*(c.ty s:ℂ)*Complex.I_sq
  refine ⟨g,ag,?_⟩
  filter_upwards [real_constant_germ diff] with s eq
  exact sub_eq_zero.mp (eq.trans (sub_eq_zero.mpr init))

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.projection_disk_of_curvature
