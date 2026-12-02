import SolitonClassification.BoundedStressDisk
import SolitonClassification.FiniteTurnBound
import SolitonClassification.PhysicalDiskLift
import SolitonClassification.TurnProjectionTrace
import SolitonClassification.LocalTraceTaylorDisk

noncomputable section
open Complex Metric Set Filter
open scoped Topology ENNReal
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open ComplexStress CurvatureStrip

/-- The holomorphic radius of a single real unit-direction tangent component
is bounded by the physical curvature Taylor radius at the same arclength. -/
theorem projected_tangent_disk_le_curvature_radius (c : ClosedUnitFrenetCurve) (a b vx vy t u v : ℝ)
    (law : ∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) (unit : u^2+v^2=1) {R : ℝ} {G : ℂ → ℂ}
    (hol : AnalyticOnNhd ℂ G (ball (t:ℂ) R))
    (proj : ∀ᶠ s : ℝ in 𝓝 t, G (s:ℂ)=((u*c.tx s+v*c.ty s : ℝ):ℂ)) :
    ENNReal.ofReal R ≤ (realTaylorSeries c.k t).radius := by
  obtain ⟨p,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  obtain ⟨H,_,g,rg⟩:=physical_widths_nonempty p c.period_pos
  have rep : Represents c.k H g := hk ▸ rg
  let P:=realTaylorSeries c.k t
  by_contra! short
  have fin : P.radius ≠ ⊤ := (short.trans_le le_top).ne
  let r := P.radius.toReal
  have hr : 0<r := ENNReal.toReal_pos (realTaylor_germ rep t).radius_pos.ne' fin
  have eq : ENNReal.ofReal r=P.radius := ENNReal.ofReal_toReal fin
  have ltR : r<R := ENNReal.toReal_lt_of_lt_ofReal short
  obtain ⟨f,af,tr⟩:=taylor_real_disk hr rep eq.le
  have center : ∀ᶠ s : ℝ in 𝓝 t, (s:ℂ)∈ball (t:ℂ) r :=
    continuous_ofReal.continuousAt (ball_mem_nhds _ hr)
  have trG : ∀ᶠ s : ℝ in 𝓝 t, f (s:ℂ)=(c.k s:ℂ) := center.mono tr
  obtain ⟨Y,θ,sy,yf,zero,dt⟩:=physical_disk_lift p t hr af (hk ▸ trG)
  have aθ : AnalyticOnNhd ℂ θ (ball (t:ℂ) r) := fun z hz =>
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((isOpen_ball.eventually_mem hz).mono (fun w hw => (dt w hw).differentiableAt))
  have form:=c.tangent_projection_holomorphic_formula t u v hr
    (hol.mono (ball_subset_ball ltR.le)) aθ dt zero trG proj
  obtain ⟨w,_,mx⟩ := (isCompact_closedBall (t:ℂ) r).exists_isMaxOn
    ⟨(t:ℂ),mem_closedBall_self hr.le⟩
    ((hol.continuousOn.mono (closedBall_subset_ball ltR)).norm)
  have control := state_bound_of_finite_turn (convex_ball (t:ℂ) r) (mem_ball_self hr)
    (fun z hz => (show ‖z-(t:ℂ)‖ < r by simpa only [mem_ball,dist_eq_norm] using hz).le) sy.derivative
    (fun z hz => by rw [yf z hz]; exact dt z hz)
    (fun z hz => im_turn_le_of_projection_bound (c.projectionPhase_norm t u v unit)
      (form hz) (mx (ball_subset_closedBall hz)))
  obtain ⟨d,Z,hd,sz,agree⟩:=bounded_disk_enlargement hr sy control
  have az : AnalyticOnNhd ℂ (fun z => Z z 0) (ball (t:ℂ) (r+d)) :=
    fun z hz => analyticAt_pi_iff.mp (sz.analytic z hz) 0
  have trace : ∀ᶠ s : ℝ in 𝓝 t, Z (s:ℂ) 0=(c.k s:ℂ) := center.mono (fun s h =>
    (congrFun (agree h) 0).trans ((yf _ h).trans (tr s h)))
  have extended : RealDiskTrace c.k t (r+d) := ⟨fun z=>Z z 0,az,trace⟩
  have contra:=extended.le_radius (add_pos hr hd)
  change ENNReal.ofReal (r+d) ≤ P.radius at contra
  rw [←eq] at contra
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (add_pos hr hd)).mpr (by linarith))) contra

/-- One spatial coordinate on a complex disk suffices; its real trace is
needed only in a neighborhood of the expansion point. -/
theorem projected_position_disk_le_curvature_radius (c : ClosedUnitFrenetCurve) (a b vx vy t u v : ℝ)
    (law : ∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) (unit : u^2+v^2=1) {R : ℝ} (rp : 0<R) {G : ℂ → ℂ}
    (hol : AnalyticOnNhd ℂ G (ball (t:ℂ) R))
    (proj : ∀ᶠ s : ℝ in 𝓝 t, G (s:ℂ)=((u*c.x s+v*c.y s : ℝ):ℂ)) :
    ENNReal.ofReal R ≤ (realTaylorSeries c.k t).radius := by
  apply c.projected_tangent_disk_le_curvature_radius a b vx vy t u v law unit
    (fun z hz => (hol z hz).deriv)
  have near : ∀ᶠ s : ℝ in 𝓝 t, (s:ℂ)∈ball (t:ℂ) R :=
    continuous_ofReal.continuousAt (ball_mem_nhds _ rp)
  filter_upwards [near,eventually_eventually_nhds.mpr proj] with s hs eq
  have h := (hol _ hs).differentiableAt.hasDerivAt.comp_ofReal
  have m := (((c.dx s).const_mul u).add ((c.dy s).const_mul v)).ofReal_comp
  exact h.unique (m.congr_of_eventuallyEq eq)

theorem single_projected_position_disk_circle (c : ClosedUnitFrenetCurve) (a b vx vy t u v : ℝ)
    (law : ∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) (unit : u^2+v^2=1) {G : ℂ → ℂ}
    (hol : AnalyticOnNhd ℂ G (ball (t:ℂ) (periodDiskRadius c.period)))
    (proj : ∀ᶠ s : ℝ in 𝓝 t, G (s:ℂ)=((u*c.x s+v*c.y s : ℝ):ℂ)) :
    ∃(K:ℝ) (O Z:ℂ),K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I) :=
  c.single_real_taylor_disk_circle a b vx vy t law
    (c.projected_position_disk_le_curvature_radius a b vx vy t u v law unit
      (periodDiskRadius_pos c.period_pos) hol proj)

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.single_projected_position_disk_circle
