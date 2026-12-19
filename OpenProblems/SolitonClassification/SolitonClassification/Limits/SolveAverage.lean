import SolitonClassification.Limits.ScalarGraph

/-! # The two simple roots continue to real analytic reversible periodic solutions -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

structure Solved (e y : ℝ) (z : Box) : Prop where
  equation : residual ((e,y),z)=0
  reflection : rev z=z
  mean : avg (xRate z)=0

theorem solve_average {q : ℝ} (h : q^2=3*γ) :
    ∃ (y : ℝ → ℝ) (z : ℝ → Box), AnalyticAt ℝ y 0 ∧ AnalyticAt ℝ z 0 ∧
    y 0=q ∧ z 0=base q ∧ ∀ᶠ e in 𝓝 0, Solved e (y e) (z e) := by
  obtain ⟨f,i,j,k,l⟩ := symmetric_graph q
  let F (p : ℝ × ℝ) := avg (xRate (f p))
  have a : AnalyticAt ℝ F (0,q) :=
    ((avg.contDiff.comp x_cd).contDiffAt.analyticAt).comp i
  have b : F (0,q)=0 := by unfold F;rw [j,avg_x,h];ring
  have c : HasDerivAt (fun y => F (0,y)) (-2*q/3) q := by
    have m := (((hasDerivAt_id' q).pow 2).div_const 3).const_sub γ
    apply (m.congr_deriv (by norm_num;ring : _= -2*q/3)).congr_of_eventuallyEq
    filter_upwards [k] with y w
    change avg (xRate (f (0,y)))=γ-y^2/3
    rw [w,avg_x]
  obtain ⟨y,u,v,w,_⟩ := scalar_graph a b c (by nlinarith [γ_pos])
  have d : AnalyticAt ℝ (fun e => (e,y e)) 0 := (contDiffAt_id.prodMk (u.contDiffAt (n:=ω))).analyticAt
  have i' : AnalyticAt ℝ f ((fun e => (e,y e)) 0) := by simpa only [v] using i
  have r := AnalyticAt.comp (f:=fun t => (t,y t)) i' d
  refine ⟨y,fun e => f (e,y e),u,r,v,by simp only [v,j],?_⟩
  have m := d.continuousAt
  rw [ContinuousAt,v] at m
  filter_upwards [m.eventually l,w] with e p s
  exact ⟨p.1,p.2,s⟩

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.solve_average
