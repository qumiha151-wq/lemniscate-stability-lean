import SolitonClassification.CurvatureProjectionDisk
import SolitonClassification.StripPositiveWidth

noncomputable section
open Complex Set Filter Metric
open scoped Topology
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open CurvatureStrip ComplexStress

theorem projection_real_analytic (c : ClosedUnitFrenetCurve) (a b vx vy u v : ℝ)
    (law : ∀s,c.positionForce s = -a*c.normalSupport s-b*c.tangentSupport s+vx*c.ty s-vy*c.tx s)
    (t : ℝ) : AnalyticAt ℝ (fun s : ℝ => (↑(u*c.x s+v*c.y s):ℂ)) t := by
  obtain ⟨p,hk⟩ := c.exists_centered_profile_with_curvature a b vx vy law
  obtain ⟨r,rp,chart⟩ := stress_uniform_existence a b ‖physicalState p t‖ (norm_nonneg _)
  obtain ⟨Z,init,sol⟩ := chart (t:ℂ) (physicalState p t) le_rfl
  have axis := physical_germ p ((isOpen_ball.eventually_mem (mem_ball_self (x:=(t:ℂ)) rp)).mono
    (fun w hw => sol.derivative w hw)) init
  have curvature : RealDiskTrace c.k t r := ⟨fun z => Z z 0,fun z hz =>
    analyticAt_pi_iff.mp (sol.analytic z hz) 0,
    axis.mono (fun w eq => by simpa only [physical_curvature,hk] using congrFun eq 0)⟩
  obtain ⟨g,ag,tr⟩ := c.projection_disk_of_curvature u v t rp curvature
  have at0 := (ag (t:ℂ) (mem_ball_self rp)).restrictScalars.comp (Complex.ofRealCLM.analyticAt t)
  exact at0.congr tr

theorem deriv_projection_eq_velocity (c : ClosedUnitFrenetCurve) (u v : ℝ) :
    deriv (fun s : ℝ => (↑(u*c.x s+v*c.y s):ℂ)) =
      fun s : ℝ => (↑(u*c.tx s+v*c.ty s):ℂ) :=
  funext fun s => (((c.dx s).const_mul u).add ((c.dy s).const_mul v)).ofReal_comp.deriv

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.projection_real_analytic
