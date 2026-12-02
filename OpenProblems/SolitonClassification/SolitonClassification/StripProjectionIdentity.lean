import SolitonClassification.PhysicalTurnEscape
import SolitonClassification.CurvatureProjectionDisk

noncomputable section
open Complex Set Filter Metric
open scoped Topology
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open CurvatureStrip CurvatureContinuation MeromorphicCurvature

/-- Where both branches are ordinary, the square of the projected tangent
derivative is determined by the physical curvature and unit tangent. -/
theorem projection_square_on_strip (c : ClosedUnitFrenetCurve) (u v : ℝ)
    (unit : u^2+v^2=1) {R H : ℝ} (rp : 0<R) (leH : R≤H) {f G : ℂ → ℂ}
    (rf : Represents c.k R f) (af : AnalyticOnNhd ℂ f (strip R))
    (rg : Represents (fun s => u*c.tx s+v*c.ty s) H G) :
    ∀ z∈strip R, AnalyticAt ℂ G z → (deriv G z)^2 = f z^2*(1-G z^2) := by
  let N := fun s => -u*c.ty s+v*c.tx s
  let V := fun s => u*c.tx s+v*c.ty s
  have dv (s : ℝ) : HasDerivAt V (c.k s*N s) s := by
    apply (((c.dtx s).const_mul u).add ((c.dty s).const_mul v)).congr_deriv
    dsimp [N]
    ring
  have df (s : ℝ) : deriv G (s:ℂ) = (↑(c.k s * N s):ℂ) :=
    (restriction_derivative rg.axis rg.trace s).trans (congrArg (fun x:ℝ => (x:ℂ)) (dv s).deriv)
  let E := fun z => (deriv G z)^2 - f z^2*(1-G z^2)
  have ae {z : ℂ} (hz : z∈strip R) (ag : AnalyticAt ℂ G z) : AnalyticAt ℂ E z :=
    (ag.deriv.pow 2).sub ((af z hz).pow 2 |>.mul (analyticAt_const.sub (ag.pow 2)))
  have me : MeromorphicOn E (strip R) := by
    intro z hz
    have ag := (rg.normal (show z∈strip H from lt_of_lt_of_le hz leH)).meromorphicAt
    have mOne : MeromorphicAt (fun _ : ℂ => (1:ℂ)) z := analyticAt_const.meromorphicAt
    exact (ag.deriv.pow 2).sub (((af z hz).pow 2).meromorphicAt.mul (mOne.sub (ag.pow 2)))
  have real (s : ℝ) : E (s:ℂ)=0 := by
    have py : V s^2+N s^2=1 := by
      calc V s^2+N s^2 = (u^2+v^2)*(c.tx s^2+c.ty s^2) := by dsimp [V,N]; ring
           _ = 1 := by rw [unit,c.unit,one_mul]
    dsimp only [E]
    rw [df,rf.trace,rg.trace]
    norm_cast
    change (c.k s*N s)^2-c.k s^2*(1-V s^2)=0
    linear_combination c.k s^2*py
  have zeroIn : (0:ℂ)∈strip R := by simpa [strip] using rp
  have zeroG : AnalyticAt ℂ G 0 := by simpa using rg.axis 0
  have base : E =ᶠ[𝓝 (0:ℂ)] (fun _ => 0) := by
    apply ((ae zeroIn zeroG).frequently_eq_iff_eventually_eq analyticAt_const).mp
    by_contra! no
    have n : ∀ᶠ z in 𝓝[≠] ((0:ℝ):ℂ), E z ≠ 0 := by simpa using no
    obtain ⟨s,ne⟩ := ((real_axis_punctured 0).eventually n).exists
    exact ne (real s)
  have at0 : meromorphicOrderAt E 0=⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (base.filter_mono nhdsWithin_le_nhds)
  intro z hz ag
  have top : meromorphicOrderAt E z=⊤ := by
    by_contra ne
    exact (me.meromorphicOrderAt_ne_top_of_isPreconnected (strip_convex R).isPreconnected hz zeroIn ne) at0
  have ne := meromorphicOrderAt_eq_top_iff.mp top
  have atZ := (((ae hz ag).meromorphicNFAt).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (analyticAt_const (v := (0:ℂ))).meromorphicNFAt).mp ne
  exact sub_eq_zero.mp atZ.eq_of_nhds

/-- A normalized meromorphic direction projection is ordinary wherever
a holomorphic disk for the physical curvature is already available. -/
theorem analytic_velocity_on_curvature_disk (c : ClosedUnitFrenetCurve) (u v t : ℝ)
    {R H : ℝ} (rp : 0<R) (leH : R≤H) {G : ℂ → ℂ}
    (rg : Represents (fun s => u*c.tx s+v*c.ty s) H G) (curvature : RealDiskTrace c.k t R) :
    AnalyticOnNhd ℂ G (ball (t:ℂ) R) := by
  obtain ⟨P,hP,tr⟩:=c.projection_disk_of_curvature u v t rp curvature
  let D := ball (t:ℂ) R
  have ax : ∀ᶠ s:ℝ in 𝓝 t, (s:ℂ)∈D := continuous_ofReal.continuousAt (ball_mem_nhds _ rp)
  have eqR : ∀ᶠ s:ℝ in 𝓝 t, deriv P (s:ℂ)=G (s:ℂ) := by
    filter_upwards [ax,eventually_eventually_nhds.mpr tr] with s hs h
    have p := (hP _ hs).differentiableAt.hasDerivAt.comp_ofReal
    have m := (((c.dx s).const_mul u).add ((c.dy s).const_mul v)).ofReal_comp
    rw [rg.trace]
    exact p.unique (m.congr_of_eventuallyEq h)
  have da : AnalyticOnNhd ℂ (deriv P) D := fun z hz => (hP z hz).deriv
  have germ : deriv P=ᶠ[𝓝 (t:ℂ)] G := by
    apply ((da _ (mem_ball_self rp)).frequently_eq_iff_eventually_eq (rg.axis t)).mp
    by_contra! no
    obtain ⟨s,ne,yes⟩ := (((real_axis_punctured t).eventually no).and (eqR.filter_mono nhdsWithin_le_nhds)).exists
    exact ne yes
  have inc (z : ℂ) (hz : z∈D) : z∈strip H := lt_of_lt_of_le (real_center_ball_subset_strip t R hz) leH
  have eq := normalized_identity_on (U := D) (convex_ball _ _).isPreconnected
    (fun z hz => (da z hz).meromorphicNFAt) (fun z hz => rg.normal (inc z hz)) (mem_ball_self rp) germ
  intro z hz
  exact (analyticAt_congr ((isOpen_ball.eventually_mem hz).mono (fun y hy=>eq hy))).mp (da z hz)

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.projection_square_on_strip
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.analytic_velocity_on_curvature_disk
