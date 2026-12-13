import Migration.ResponseJacobi

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution
open PhysicalModes Flow
open Flow.SmoothPeriodicImmersion
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {γ : ℝ → ℝ → ℂ} {r : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
  {B : Members} {A : ℝ → ℝ → ℝ → ℝ}

/-- Express the clock-corrected physical response in the native time of
the chosen orbit. The variable clock shift has already been differentiated. -/
theorem response_native_jacobi (p : Evolution γ r f B A) (s c : ℝ)
    {H : ℝ} {θ : ℝ → ℝ → ℝ} (pos : 0 < r s)
    (h : 0 < H) (q : PhasePath H θ) (init : θ 0 = f s) {τ : ℝ} (hτ : τ ∈ Ioc 0 H) (u : ℝ) :
    let t := runTime (r s) θ τ
    let R := radiusFromPhase (r s) θ τ
    let z := response B c s t
    let S := angularJet z
    let v := fun x => R*curvature ((B s).position t) x
    let w := deriv v u
    let j := deriv (deriv v) u
    let U := R^3*A s t u
    HasDerivAt (fun η => response B c s (runTime (r s) θ η) u)
      (-S 4 u-(5/2)*(v u)^2*S 2 u+(U-5*v u*w)*S 1 u-
        (3*w^2+4*v u*j+(3/2)*(v u)^4)*z u) τ := by
  let t := runTime (r s) θ τ
  have ht : 0 < t := (runTime_zero _ _).symm.trans_lt (q.clock_strict pos hτ.1)
  obtain ⟨C,sm,flow,_,per,eq⟩ := p.response_family s c (half_pos ht)
  have hu : runTime (r s) θ τ ∈ Ioi (t/2) := half_lt_self ht
  obtain ⟨same,tan,norm⟩ := eq _ hu
  have un : ∀ x, speed ((C s).position (runTime (r s) θ τ)) x = radiusFromPhase (r s) θ τ := by
    rw [same,(p.orbits s).realize h q init τ ⟨hτ.1.le,hτ.2⟩]
    exact uniform_native q pos _ τ
  have der := angular_heat_hasDerivAt C isOpen_univ sm (fun a _ => flow a)
    (mem_univ s) (runTime (r s) θ) hu (q.clock_rate (r s) τ) un PhysicalModes.period_pos
    (fun a _ => per a _ hu) u
  dsimp only at der
  rw [same,tan,norm] at der
  apply der.congr_of_eventuallyEq
  filter_upwards [(q.clock_cont (r s)).continuousAt.eventually
    (isOpen_Ioi.mem_nhds hu)] with η hη
  exact congrFun (eq _ hη).2.2.symm u

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Evolution.response_native_jacobi
