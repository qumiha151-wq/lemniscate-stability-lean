import Migration.GaugePanel

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Square
variable {f : ℝ → ℝ} {r : ℝ}

theorem shift_integral (p : Function.Periodic f period) (φ : ℝ) :
    (∫ x in (0:ℝ)..period, f (x+φ)) = ∫ x in (0:ℝ)..period, f x := by
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm period φ,
    p.intervalIntegral_add_eq φ 0,zero_add]

theorem translated_U (sm : ContDiff ℝ ∞ f) (per : Function.Periodic f period)
    (φ x : ℝ) : scalarU (fun y => f (y+φ)) x = scalarU f (x+φ) := by
  let q := fun y => f (y+φ)
  have sq : ContDiff ℝ ∞ q := sm.comp (contDiff_id.add contDiff_const)
  have pq : Function.Periodic q period := fun y => by unfold q; rw [add_right_comm,per]
  have eq (j : ℕ) (y : ℝ) : iteratedDeriv j q y = iteratedDeriv j f (y+φ) := by
    unfold q
    rw [iteratedDeriv_comp_add_const]
  have pst : Function.Periodic (stress f) period := by
    intro y
    simp only [stress,periodic_jet per 1 y,periodic_jet per 2 y]
  have log : logRate q = logRate f := by
    have st : stress q = fun y => stress f (y+φ) := by funext; simp only [stress,eq]
    rw [logRate,logRate,st,average,average,shift_integral pst]
  let w := fun y => scalarU q y - scalarU f (y+φ)
  have d (y : ℝ) : HasDerivAt w 0 y := by
    apply ((scalarU_deriv sq y).sub ((scalarU_deriv sm (y+φ)).comp y
      ((hasDerivAt_id' y).add_const φ))).congr_deriv
    simp only [log,normalRate,eq,mul_one,sub_self]
  have constant : w = fun _ => w x :=
    funext (fun y => is_const_of_deriv_eq_zero (fun z => (d z).differentiableAt)
      (fun z => (d z).deriv) y x)
  have cq := continuous_iff_continuousAt.mpr (fun z => (scalarU_deriv sq z).continuousAt)
  have cf := continuous_iff_continuousAt.mpr (fun z => (scalarU_deriv sm z).continuousAt)
  have c : Continuous (fun y => scalarU f (y+φ)) := cf.comp (continuous_id'.add continuous_const)
  have z : (∫ y in (0:ℝ)..period, w y) = 0 := by
    rw [show w = fun y => scalarU q y - scalarU f (y+φ) from rfl,
      intervalIntegral.integral_sub (cq.intervalIntegrable ..) (c.intervalIntegrable ..),
      shift_integral (scalarU_periodic sm per),scalarU_integral sm per,
      scalarU_integral sq pq,sub_zero]
  rw [constant,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at z
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left period_pos.ne')

theorem Template.translate (t : Template r f) (φ : ℝ) :
    Template r (fun y => f (y+φ)) := by
  have e (j : ℕ) (x : ℝ) : rootJet r (fun y => f (y+φ)) j x = rootJet r f j (x+φ) := by
    rw [rootJet,rootJet,iteratedDeriv_comp_add_const]
  refine ⟨t.smooth.comp (contDiff_id.add contDiff_const),?_,?_,?_,?_,?_⟩
  · intro y
    dsimp only
    rw [add_right_comm,t.per]
  · intro x
    rw [e]
    exact t.bend _
  · intro x
    rw [e]
    exact t.slope _
  · intro x
    rw [e]
    exact t.jet _
  · intro x
    rw [translated_U t.smooth t.per]
    exact t.drift _

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.shift_integral
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.translated_U
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Template.translate
