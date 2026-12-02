import SolitonClassification.ProjectionPoleGerm
import SolitonClassification.StripProjectionIdentity
import SolitonClassification.FiniteProjectionBoundary
import SolitonClassification.ProjectionRealValues

noncomputable section
open Complex Set Filter Metric
open scoped Topology
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open CurvatureStrip MeromorphicCurvature

/-- A single normalized unit-tangent projection meromorphic on the strip
of half-width two periods forces the physical curvature to be globally
single-valued and meromorphic. -/
theorem global_curvature_of_meromorphic_unit_projection (c : ClosedUnitFrenetCurve) (a b vx vy u v : ℝ)
    (law : ∀s, c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+vx*c.ty s-vy*c.tx s)
    (unit : u^2+v^2=1) (extn : StripTrace (fun s=>u*c.tx s+v*c.ty s) (2*c.period)) :
    GlobalMeromorphicTrace c.k := by
  by_contra no
  obtain ⟨p,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  obtain ⟨R,t,f,_,rp,ltH,_,rf,af,bad⟩:=c.located_boundary_two_periods a b vx vy law no
  obtain ⟨_,G,rg⟩:=(widths_iff_stripTrace (mul_pos (by norm_num) c.period_pos)).mpr extn
  let w : ℂ := ⟨t,R⟩
  have wOut : w∉strip R := by simp [strip,w,abs_of_pos rp]
  have wIn : w∈strip (2*c.period) := by simpa [strip,w,abs_of_pos rp] using ltH
  apply bad w (Or.inl rfl)
  by_cases finite : AnalyticAt ℂ G w
  · have curv : RealDiskTrace c.k t R := ⟨f,af.mono (real_center_ball_subset_strip t R),
      Eventually.of_forall rf.trace⟩
    have regular := c.analytic_velocity_on_curvature_disk u v t rp ltH.le rg curv
    obtain ⟨g,ag,matchG⟩:=c.curvature_germ_at_regular_projection p hk t u v rp unit rf af regular
      (Eventually.of_forall rg.trace) finite
    exact ⟨g,ag.meromorphicAt,matchG⟩
  · exact curvature_germ_at_projection_pole (isOpen_strip R) (strip_convex R) wOut af
      (rg.normal wIn) finite (c.projection_square_on_strip u v unit rp ltH.le rf af rg)

/-- No normalization of the observed nonzero real direction is required. -/
theorem global_curvature_of_two_period_meromorphic_velocity (c : ClosedUnitFrenetCurve)
    (a b vx vy u v : ℝ)
    (law : ∀s, c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+vx*c.ty s-vy*c.tx s)
    (direction : 0<u^2+v^2) (extn : StripTrace (fun s=>u*c.tx s+v*c.ty s) (2*c.period)) :
    GlobalMeromorphicTrace c.k := by
  let d := Real.sqrt (u^2+v^2)
  have dp : 0<d := Real.sqrt_pos.mpr direction
  have ds : d^2=u^2+v^2 := Real.sq_sqrt direction.le
  have unit : (u/d)^2+(v/d)^2=1 := by
    field_simp [dp.ne']
    nlinarith only [ds]
  apply c.global_curvature_of_meromorphic_unit_projection a b vx vy (u/d) (v/d) law unit
  obtain ⟨G,mg,ag,tr⟩:=extn
  have md : MeromorphicOn (fun _ : ℂ=>(d:ℂ)) (strip (2*c.period)) := fun _ _=>analyticAt_const.meromorphicAt
  refine ⟨fun z => G z/(d:ℂ),mg.div md,fun s => (ag s).div_const,fun s => ?_⟩
  change G (s:ℂ)/(d:ℂ) = (((u/d)*c.tx s+(v/d)*c.ty s : ℝ):ℂ)
  rw [tr s]
  push_cast
  ring

theorem two_period_meromorphic_velocity_circle_or_bernoulli (c : ClosedUnitFrenetCurve)
    (a b vx vy u v : ℝ)
    (law : ∀s, c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+vx*c.ty s-vy*c.tx s)
    (direction : 0<u^2+v^2) (extn : StripTrace (fun s=>u*c.tx s+v*c.ty s) (2*c.period)) :
    (∃(K:ℝ) (O Z:ℂ),K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I)) ∨
      (b=0 ∧ BernoulliGeometry.IsBernoulliCover c a vx vy) :=
  c.meromorphic_curvature_circle_or_bernoulli a b vx vy law
    (c.global_curvature_of_two_period_meromorphic_velocity a b vx vy u v law direction extn)

/-- Observing only one real Cartesian position projection on a strip of
half-width two periods suffices to classify the entire similarity shape. -/
theorem two_period_meromorphic_position_circle_or_bernoulli (c : ClosedUnitFrenetCurve)
    (a b vx vy u v : ℝ)
    (law : ∀s, c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+vx*c.ty s-vy*c.tx s)
    (direction : 0<u^2+v^2) (extn : StripTrace (fun s=>u*c.x s+v*c.y s) (2*c.period)) :
    (∃(K:ℝ) (O Z:ℂ),K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I)) ∨
      (b=0 ∧ BernoulliGeometry.IsBernoulliCover c a vx vy) := by
  apply c.two_period_meromorphic_velocity_circle_or_bernoulli a b vx vy u v law direction
  obtain ⟨g,mg,ag,tr⟩ := extn
  refine ⟨deriv g,mg.deriv,fun s => (ag s).deriv,fun s => ?_⟩
  exact (restriction_derivative ag tr s).trans
    (congrArg (fun r : ℝ => (r:ℂ)) (((c.dx s).const_mul u).add ((c.dy s).const_mul v)).deriv)

/-- Direct physical entry point. Meromorphicity on the open strip and the
actual values of one observed coordinate on the real line suffice. -/
theorem two_period_meromorphic_position_classification (c : ClosedUnitFrenetCurve)
    (a b vx vy u v : ℝ)
    (law : ∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+vx*c.ty s-vy*c.tx s)
    (direction : 0<u^2+v^2) {G : ℂ → ℂ} (mer : MeromorphicOn G (strip (2*c.period)))
    (trace : ∀s:ℝ, G (s:ℂ)=((u*c.x s+v*c.y s : ℝ):ℂ)) :
    (∃(K:ℝ) (O Z:ℂ),K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I)) ∨
      (b=0 ∧ BernoulliGeometry.IsBernoulliCover c a vx vy) := by
  have cx := continuous_iff_continuousAt.mpr (fun s=>(c.dx s).continuousAt)
  have cy := continuous_iff_continuousAt.mpr (fun s=>(c.dy s).continuousAt)
  apply c.two_period_meromorphic_position_circle_or_bernoulli a b vx vy u v law direction
  exact stripTrace_of_meromorphic_real_values (mul_pos (by norm_num) c.period_pos)
    ((continuous_const.mul cx).add (continuous_const.mul cy)) mer trace

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.global_curvature_of_two_period_meromorphic_velocity
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.two_period_meromorphic_position_circle_or_bernoulli
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.two_period_meromorphic_position_classification
