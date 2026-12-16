import SolitonClassification.ArcArcs

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {z w : ℝ → ℂ} {a b s t : ℝ} {h : ℝ → ℝ}

theorem label_speed (d : Regular z a) (e : Regular w b) (c : AnalyticAt ℝ h t)
    (r : w =ᶠ[𝓝 t] z ∘ h) : |deriv h t|=b/a := by
  have u := ((d.derivative (h t)).scomp t c.differentiableAt.hasDerivAt).deriv
  have f := e.rate t
  rw [r.deriv_eq,u,norm_smul,Real.norm_eq_abs,d.rate] at f
  exact (eq_div_iff d.pos.ne').mpr f

theorem label_constant (d : Regular z a) (e : Regular w b) (c : AnalyticAt ℝ h t)
    (r : w =ᶠ[𝓝 t] z ∘ h) : ∀ᶠ x in 𝓝 t, HasDerivAt h (deriv h t) x := by
  have v := label_speed d e c r
  have u : deriv h t≠0 := abs_pos.mp (v ▸ div_pos e.pos d.pos)
  have f : ∀ᶠ x in 𝓝 t, deriv h x≠ -deriv h t :=
    c.deriv.continuousAt.eventually_ne (by intro k;exact u (by linarith))
  filter_upwards [c.eventually_analyticAt,eventually_eventually_nhds.mpr r,f] with x k y o
  have a := (label_speed d e k y).trans v.symm
  exact k.differentiableAt.hasDerivAt.congr_deriv ((abs_eq_abs.mp a).resolve_right o)

theorem linear_germ {p : ℝ}
    (d : ∀ᶠ x in 𝓝 t, HasDerivAt h p x) :
    h =ᶠ[𝓝 t] (fun x => h t+p*(x-t)) := by
  obtain ⟨r,hr,f⟩ := Metric.eventually_nhds_iff_ball.mp d
  let g := fun x => h x-p*x
  have u (x) (a : x∈ball t r) : HasDerivAt g 0 x := by
    apply ((f x a).sub ((hasDerivAt_id' x).const_mul p)).congr_deriv
    ring
  filter_upwards [ball_mem_nhds t hr] with x hx
  have j := (convex_ball t r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=g) (f':=fun _ => (0:ℝ)) (C:=0) (fun y hy => (u y hy).hasDerivWithinAt)
    (fun _ _ => by simp) (mem_ball_self hr) hx
  rw [zero_mul,Real.norm_eq_abs,abs_nonpos_iff,sub_eq_zero] at j
  unfold g at j
  linarith

theorem global_alignment (d : Regular z a) (e : Regular w b)
    {u v : ℕ → ℝ} (lu : Tendsto u atTop (𝓝 s)) (lv : Tendsto v atTop (𝓝[≠] t))
    (eq : ∀ n, z (u n)=w (v n)) :
    ∃ p, |p|=b/a ∧ ∀ x, w x=z (s+p*(x-t)) := by
  obtain ⟨h,c,j,r⟩ := local_alignment d e lu lv eq
  refine ⟨deriv h t,label_speed d e c r,?_⟩
  let f := fun x => s+deriv h t*(x-t)
  have a : ContDiff ℝ ω f := by unfold f;fun_prop
  have v : w =ᶠ[𝓝 t] z ∘ f := by
    filter_upwards [r,linear_germ (label_constant d e c r)] with x w y
    simpa only [Function.comp_apply,y,j,f] using w
  have i : AnalyticOnNhd ℝ w univ := fun _ _ => e.smooth.contDiffAt.analyticAt
  have k : AnalyticOnNhd ℝ (z ∘ f) univ :=
    fun _ _ => (d.smooth.comp a).contDiffAt.analyticAt
  exact fun x => i.eqOn_of_preconnected_of_eventuallyEq k isPreconnected_univ
    (mem_univ t) v (mem_univ x)

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.label_speed
#print axioms ClosedSimilarity.ShapeMoments.Shooting.label_constant
#print axioms ClosedSimilarity.ShapeMoments.Shooting.global_alignment
