import SolitonClassification.PeriodicCurvatureDisk
import SolitonClassification.StripTaylorSeries

noncomputable section
open Complex Set Filter Metric
open scoped Topology ENNReal
namespace ClosedSimilarity.CurvatureStrip

/-- Real Taylor coefficients at just one arclength determine a holomorphic
disk of the indicated radius, with the physical trace along its entire real
diameter. The initial representative is only used locally along that axis. -/
theorem taylor_real_disk {k:ℝ→ℝ} {h r t:ℝ} (rp:0<r) {v:ℂ→ℂ} (rv:Represents k h v)
    (rad:ENNReal.ofReal r≤(realTaylorSeries k t).radius) :
    ∃g:ℂ→ℂ,AnalyticOnNhd ℂ g (ball (t:ℂ) r) ∧
      ∀s:ℝ,(s:ℂ)∈ball (t:ℂ) r→g (s:ℂ)=(k s:ℂ) := by
  let P:=realTaylorSeries k t
  let g (u:ℂ):=P.sum (u-(t:ℂ))
  have pos : 0<P.radius := (ENNReal.ofReal_pos.mpr rp).trans_le rad
  have series : HasFPowerSeriesOnBall g P (t:ℂ) P.radius := by
    simpa [g] using (P.hasFPowerSeriesOnBall pos).comp_sub (t:ℂ)
  have ag : AnalyticOnNhd ℂ g (ball (t:ℂ) r) := by
    rw [←eball_ofReal]
    exact series.analyticOnNhd.mono (eball_subset_eball rad)
  have eq0 : g=ᶠ[𝓝 (t:ℂ)] v :=
    ((hasFPowerSeriesAt_iff'.mp series.hasFPowerSeriesAt).and
      (hasFPowerSeriesAt_iff'.mp (realTaylor_germ rv t))).mono (fun _ e=>e.1.unique e.2)
  have complex_on_real (s:ℝ) (hs:s∈ball t r) : (s:ℂ)∈ball (t:ℂ) r := by
    simpa only [mem_ball,isometry_ofReal.dist_eq] using hs
  have left : AnalyticOnNhd ℝ (fun s:ℝ=>g (s:ℂ)) (ball t r) :=
    fun s hs=>(ag _ (complex_on_real s hs)).restrictScalars.comp (Complex.ofRealCLM.analyticAt s)
  have right : AnalyticOnNhd ℝ (fun s:ℝ=>v (s:ℂ)) (ball t r) :=
    fun s _=>(rv.axis s).restrictScalars.comp (Complex.ofRealCLM.analyticAt s)
  have trace:=left.eqOn_of_preconnected_of_eventuallyEq right isPreconnected_ball
    (mem_ball_self rp) (Complex.continuous_ofReal.continuousAt.tendsto.eventually eq0)
  refine ⟨g,ag,fun s hs=>(trace ?_).trans (rv.trace s)⟩
  simpa only [mem_ball,isometry_ofReal.dist_eq] using hs

end ClosedSimilarity.CurvatureStrip
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open CurvatureStrip

/-- A lower bound on the Taylor radius of the real signed curvature at a
single chosen material arclength forces a covered circle. -/
theorem single_real_taylor_disk_circle (c:ClosedUnitFrenetCurve) (a b vx vy t:ℝ)
    (law:∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s)
    (rad:ENNReal.ofReal (periodDiskRadius c.period)≤(realTaylorSeries c.k t).radius) :
    ∃(K:ℝ) (O Z:ℂ),K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I) := by
  obtain ⟨p,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  obtain ⟨h,_,v,rv⟩:=physical_widths_nonempty p c.period_pos
  obtain ⟨g,ag,rep⟩:=taylor_real_disk (periodDiskRadius_pos c.period_pos) (hk ▸ rv) rad
  obtain ⟨F,af,tr⟩:=periodize_real_disk c.period_pos c.periodic_k ag rep
  exact c.holomorphic_two_periods_circle a b vx vy law af tr

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.single_real_taylor_disk_circle
