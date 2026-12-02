import SolitonClassification.ProjectedDiskCurvature
import SolitonClassification.CurvatureProjectionDisk
import SolitonClassification.RealDiskStrip
import SolitonClassification.PhysicalTurnEscape

noncomputable section
open Complex Set Filter Metric
open scoped Topology ENNReal
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open CurvatureStrip

/-- At *each* real arclength the Taylor radii of signed curvature and of
*each* real unit-direction position projection agree, including infinity. -/
theorem projected_position_taylor_radius (c : ClosedUnitFrenetCurve) (a b vx vy t u v : ℝ)
    (law : ∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) (unit : u^2+v^2=1) :
    (realTaylorSeries (fun s => u*c.x s+v*c.y s) t).radius = (realTaylorSeries c.k t).radius := by
  obtain ⟨p,hk⟩:=c.exists_centered_profile_with_curvature a b vx vy law
  obtain ⟨h,hp,g,rg⟩:=physical_widths_nonempty p c.period_pos
  have rep : Represents c.k h g := hk ▸ rg
  have seedK : ∃l : ℝ, 0<l ∧ RealDiskTrace c.k t l := by
    have atG:=rep.axis t
    have near : ∀ᶠ z in 𝓝 (t:ℂ), AnalyticAt ℂ g z := atG.eventually_analyticAt
    obtain ⟨l,hl,ok⟩:=Metric.eventually_nhds_iff_ball.mp near
    exact ⟨l,hl,g,fun z hz => ok z hz,Eventually.of_forall rep.trace⟩
  obtain ⟨l,hl,tr⟩:=seedK
  have seedG := c.projection_disk_of_curvature u v t hl tr
  apply le_antisymm
  · apply ENNReal.le_of_forall_pos_nnreal_lt
    intro r rp small
    obtain ⟨G,ag,trace⟩:=(realDiskTrace_iff_radius (r:=(r:ℝ)) rp ⟨l,hl,seedG⟩).mpr
      (by simpa using small.le)
    simpa using c.projected_position_disk_le_curvature_radius a b vx vy t u v law unit rp ag trace
  · apply ENNReal.le_of_forall_pos_nnreal_lt
    intro r rp small
    have curv:=(realDiskTrace_iff_radius (r:=(r:ℝ)) rp ⟨l,hl,tr⟩).mpr (by simpa using small.le)
    simpa using (c.projection_disk_of_curvature u v t rp curv).le_radius rp

/-- One projected position Taylor series at one point suffices. -/
theorem single_projected_taylor_disk_circle (c : ClosedUnitFrenetCurve) (a b vx vy t u v : ℝ)
    (law : ∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) (unit : u^2+v^2=1)
    (rad : ENNReal.ofReal (periodDiskRadius c.period) ≤
      (realTaylorSeries (fun s => u*c.x s+v*c.y s) t).radius) :
    ∃(K:ℝ) (O Z:ℂ),K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I) := by
  apply c.single_real_taylor_disk_circle a b vx vy t law
  rwa [←c.projected_position_taylor_radius a b vx vy t u v law unit]

/-- A single observed real coordinate holomorphic in the strip of
half-width two arclength periods identifies a covered circle. -/
theorem two_period_projected_position_circle (c : ClosedUnitFrenetCurve) (a b vx vy u v : ℝ)
    (law : ∀s,c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s) (unit : u^2+v^2=1) {G : ℂ → ℂ}
    (hol : AnalyticOnNhd ℂ G (strip (2*c.period)))
    (proj : ∀s:ℝ, G (s:ℂ)=((u*c.x s+v*c.y s : ℝ):ℂ)) :
    ∃(K:ℝ) (O Z:ℂ),K≠0 ∧ Z≠0 ∧ (∀s,c.k s=K) ∧
      ∀s:ℝ,(c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I) := by
  apply c.all_real_two_period_taylor_radii_circle a b vx vy law
  intro t
  exact c.projected_position_disk_le_curvature_radius a b vx vy t u v law unit
    (mul_pos (by norm_num) c.period_pos) (hol.mono (real_center_ball_subset_strip t _)) (Eventually.of_forall proj)

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.projected_position_taylor_radius
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.single_projected_taylor_disk_circle
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.two_period_projected_position_circle
