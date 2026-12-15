import Migration.SlopeLaunch

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {P : ℕ → Panel} {k : ℕ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}
  {i j : ℕ} {a s l b : ℝ}

theorem Wide.initial_interior (d : Wide P k u) (close : CloseLaunch P k u)
    (hi : i ≤ 453) (hs : s ∈ Icc 0 (P i).S) :
    Interior P k u i i (s,s) := by
  let D := P i
  have kp := zero_lt_one.trans_le (d.scales.roots i hi).1
  obtain ⟨H,b,θ,h⟩ := native_history (D:=D) (a:=s) (le_refl (D.t s))
  have op := h.view 0 ⟨le_rfl,h.end_mem.1⟩
  rw [remaining,runTime_zero,sub_zero,h.launch] at op
  obtain ⟨φ,mem,z⟩ := (close i hi s hs).phase (d.periodic hi hs)
  refine ⟨φ,mem,fun x _ => ?_⟩
  change max (50000*|D.factorAt s (D.t s) (k i) * curvature (D.atCountdown s (D.t s)) x -
    u i s (x+φ)|) (|(D.factorAt s (D.t s) (k i))^3 *
    curvatureSecond (D.atCountdown s (D.t s)) x|/6) < 1
  rw [op.curve,op.second,max_lt_iff]
  constructor
  · have v := z x
    change 50000 * |iteratedDeriv 1 ((P i).initialPhase s) x / k i-u i s (x+φ)| < 1
    linarith only [v]
  · rw [abs_div,abs_of_pos (pow_pos kp 3),div_lt_iff₀ (by norm_num),
      div_lt_iff₀ (pow_pos kp 3)]
    have v : |iteratedDeriv 3 (D.initialPhase s) x| ≤ 3*(k i)^3 := (d.self_near hi hs).start x
    linarith only [v,pow_pos kp 3]

theorem Wide.make_data (d : Wide P k u) (close : CloseLaunch P k u)
    (joint : ∀ i ≤ 453, Continuous (Function.uncurry (u i)))
    (rows : ∀ i ≤ 453, ∀ s ∈ Ioo 0 (P i).S, Nonempty (Square.Uniform (k i) (u i s))) :
    UniformData P k u := ⟨joint,rows,fun i hi => d.initial_interior close hi (P i).start⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Wide.initial_interior
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Wide.make_data
