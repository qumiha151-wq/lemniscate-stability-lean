import LengthGrowth.ActualFlow.RadialEndpointContinuation
import LengthGrowth.ActualFlow.ForwardGeometry

noncomputable section
open Set Filter
open scoped Topology ContDiff
open LengthGrowth.ActualFlow
namespace LengthGrowth.RadialWiener

/-- At a positive time of an actual forward immersion, the lower bounds in
the material labels on preceding times suffice for extending its angular
coordinate through and beyond that time, with the original winding shift. -/
theorem forward_chart_across_endpoint (D : ForwardImmersion) {T A : ℝ} (ht : 0<T) (ha : 0<A)
    (R : ℝ → ℝ) (cr : ContinuousAt R T) (pr : 0<R T)
    (before : ∀u,∀ᶠ t in 𝓝[<] T, R t/2≤‖D.position t u‖ ∧
      R t*‖deriv (D.position t) u‖≤8*radialCross (D.position t u) (deriv (D.position t) u))
    (prior : ∃ᶠ s in 𝓝[<] T, ∃φ:ℝ→ℝ,ContDiff ℝ ∞ φ ∧
      (∀u,φ (u+D.period)=φ u+A) ∧ ∀u,D.position s u=(‖D.position s u‖:ℂ)*axis (φ u)) :
    ∃U:Set ℝ,IsOpen U ∧ T∈U ∧ U⊆Ioi 0 ∧ Nonempty (MaterialPolarChart U D.period A D.position) := by
  have opened := (isOpen_Ioi (a:=(0:ℝ))).prod (isOpen_univ (X:=ℝ))
  have q (u:ℝ) : (T,u)∈Ioi 0 ×ˢ (univ:Set ℝ) := ⟨ht,mem_univ _⟩
  have x (u) := D.interior_joint_smooth.continuousOn.continuousAt (opened.mem_nhds (q u))
  have v (u) := (joint_smooth_deriv_space isOpen_Ioi D.interior_joint_smooth).continuousOn.continuousAt
    (opened.mem_nhds (q u))
  apply extend_material_polar_chart isOpen_Ioi ht D.period_pos ha D.interior_joint_smooth
    (fun t hs=>D.periodic t hs.le) v _ prior
  intro u
  apply material_endpoint (T:=T) (X:=fun s=>D.position s u) (V:=fun s=>deriv (D.position s) u) cr _ _ pr
    (D.immersion T ht.le u) (before u)
  · exact (x u).comp (x:=T) (g:=Function.uncurry D.position) (f:=fun s=>(s,u)) (continuousAt_id.prodMk continuousAt_const)
  · exact (v u).comp (x:=T) (g:=fun z:ℝ×ℝ=>deriv (D.position z.1) z.2) (f:=fun s=>(s,u)) (continuousAt_id.prodMk continuousAt_const)

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.forward_chart_across_endpoint
