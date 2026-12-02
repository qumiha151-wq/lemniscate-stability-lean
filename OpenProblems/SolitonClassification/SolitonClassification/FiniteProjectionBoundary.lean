import SolitonClassification.PhysicalTurnEscape
import SolitonClassification.TurnProjectionTrace

noncomputable section
open Complex Set Filter Metric
open scoped Topology
namespace ClosedSimilarity.CurvatureStrip

theorem bound_vertical_at_regular_endpoint {g : ℂ → ℂ} (t : ℝ) {R : ℝ} (rp : 0<R)
    (hol : AnalyticOnNhd ℂ g (ball (t:ℂ) R)) (atEnd : AnalyticAt ℂ g (⟨t,R⟩:ℂ)) :
    ∃ M : ℝ, ∀ z∈upperVertical t R, ‖g z‖ ≤ M := by
  let line := fun y : ℝ => (t:ℂ)+(y:ℂ)*I
  have line_eq (y : ℝ) : line y=(⟨t,y⟩:ℂ) := by apply Complex.ext <;> simp [line]
  have cl : Continuous line := by dsimp [line]; fun_prop
  have hb (y : ℝ) (hy : y∈Icc 0 R) : AnalyticAt ℂ g (line y) := by
    obtain lt|eq := lt_or_eq_of_le hy.2
    · exact hol _ (upperVertical_subset_ball t R (by rw [line_eq]; exact ⟨rfl,hy.1,lt⟩))
    · simpa [eq,line_eq] using atEnd
  have cont : ContinuousOn (fun y : ℝ => ‖g (line y)‖) (Icc 0 R) :=
    fun y hy => (((hb y hy).continuousAt.comp cl.continuousAt).norm).continuousWithinAt
  obtain ⟨x,_,maximal⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr rp.le) cont
  refine ⟨‖g (line x)‖,fun z hz => ?_⟩
  have matchZ : line z.im=z := (line_eq _).trans (Complex.ext hz.1.symm rfl)
  rw [←matchZ]
  exact maximal ⟨hz.2.1,hz.2.2.le⟩

end ClosedSimilarity.CurvatureStrip
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open CurvatureStrip ComplexStress

/-- At an ordinary endpoint of a normalized tangent projection, the
physical holomorphic curvature reaches a compatible boundary germ. -/
theorem curvature_germ_at_regular_projection (c : ClosedUnitFrenetCurve) {a b R : ℝ}
    (p : PeriodicSupportProfile a b c.period) (hk : p.k=c.k) (t u v : ℝ) (rp : 0<R)
    (unit : u^2+v^2=1) {G f : ℂ → ℂ} (rf : Represents c.k R f)
    (af : AnalyticOnNhd ℂ f (strip R)) (ag : AnalyticOnNhd ℂ G (ball (t:ℂ) R))
    (proj : ∀ᶠ s : ℝ in 𝓝 t,G (s:ℂ)=((u*c.tx s+v*c.ty s:ℝ):ℂ))
    (atEnd : AnalyticAt ℂ G (⟨t,R⟩:ℂ)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (⟨t,R⟩:ℂ) ∧ g =ᶠ[𝓝[strip R] (⟨t,R⟩:ℂ)] f := by
  have ad := af.mono (real_center_ball_subset_strip t R)
  have axis : ∀ᶠ s : ℝ in 𝓝 t, f (s:ℂ)=(c.k s:ℂ) := Eventually.of_forall rf.trace
  obtain ⟨Y,θ,sy,agree,zero,dt⟩ := physical_disk_lift p t rp ad (hk ▸ axis)
  have aθ : AnalyticOnNhd ℂ θ (ball (t:ℂ) R) := fun z hz =>
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((isOpen_ball.eventually_mem hz).mono (fun w hw => (dt w hw).differentiableAt))
  have form := c.tangent_projection_holomorphic_formula t u v rp ag aθ dt zero axis proj
  obtain ⟨M,cap⟩ := bound_vertical_at_regular_endpoint t rp ag atEnd
  have control := state_bound_of_finite_turn (upperVertical_convex t R) (upperVertical_center t rp)
    (upperVertical_norm_sub t R) (fun z hz => sy.derivative z (upperVertical_subset_ball t R hz))
    (fun z hz => by rw [agree z (upperVertical_subset_ball t R hz)]; exact dt z (upperVertical_subset_ball t R hz))
    (B := Real.log (2*M+1)) (fun z hz => im_turn_le_of_projection_bound
      (c.projectionPhase_norm t u v unit) (form (upperVertical_subset_ball t R hz)) (cap z hz))
  exact holomorphic_germ_of_bounded_vertical_state rp t sy (fun z hz => agree z hz) af control

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.curvature_germ_at_regular_projection
