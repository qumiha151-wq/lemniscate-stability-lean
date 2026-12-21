import Migration.Carrier.LapEvolution

/-! # Signed covers have the same image and multiply length by the absolute multiplicity -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Degree
open Gap Repeat
variable {F : ℝ → ℝ → ℂ} {X Y : ℝ → ℂ} {c x s t T : ℝ} {m n : ℤ}

theorem lap_average {f : ℝ → ℝ} (p : Function.Periodic f (2*π)) (d : Continuous f)
    (r : m ≠ 0) : (∫ x in (0:ℝ)..2*π, f (m*x)) = ∫ x in (0:ℝ)..2*π, f x := by
  have j := increment (f:=fun y => ∫ x in (0:ℝ)..y, f x)
    (b:=∫ x in (0:ℝ)..2*π, f x) (fun y => by
      simpa only [zero_add] using p.intervalIntegral_add_eq_add 0 y
        (fun a b => d.intervalIntegrable a b)) 0 m
  simp only [zero_add,intervalIntegral.integral_same] at j
  have l : (m:ℝ) ≠ 0 := by exact_mod_cast r
  rw [intervalIntegral.integral_comp_mul_left f l,mul_zero,j,smul_eq_mul,inv_mul_cancel_left₀ l]

theorem lap_length (p : Function.Periodic X (2*π)) (d : ContDiff ℝ 1 X) (r : m ≠ 0) :
    length (lap m X) = |(m:ℝ)| * length X := by
  let f := fun x => ‖deriv X x‖
  have g : Function.Periodic f (2*π) := fun x => congrArg norm (derivative_periodic p x)
  have j := lap_average g (d.continuous_deriv le_rfl).norm r
  have y (x : ℝ) : ‖deriv (lap m X) x‖ = |(m:ℝ)| * f (m*x) := lap_speed _ _ _
  unfold length
  simp_rw [y]
  rw [intervalIntegral.integral_const_mul,j]

theorem lap_image (p : Function.Periodic X (2*π)) (r : m ≠ 0) (v : ℂ) :
    (height v ∘ lap m X) '' cell = (height v ∘ X) '' cell := by
  ext y
  constructor
  · rintro ⟨x,_,rfl⟩
    obtain ⟨z,h,e⟩ := p.exists_mem_Ico period_pos (m*x) 0
    rw [zero_add] at h
    exact ⟨z,Ico_subset_Icc_self h,congrArg (height v) e.symm⟩
  rintro ⟨x,_,rfl⟩
  have l : (m:ℝ) ≠ 0 := by exact_mod_cast r
  obtain ⟨z,h,e⟩ := (periodic_lap p m).exists_mem_Ico period_pos (x/m) 0
  rw [zero_add] at h
  refine ⟨z,Ico_subset_Icc_self h,congrArg (height v) ?_⟩
  rw [← e,lap,mul_div_cancel₀ _ l]

theorem lap_gap (p : Function.Periodic X (2*π)) (d : Function.Periodic Y (2*π)) (r : m ≠ 0)
    (v : ℂ) : gap v (lap m X) (lap m Y) = gap v X Y := by
  rw [gap,gap,top,top,bottom,bottom,lap_image p r,lap_image d r]

end Degree

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Degree.lap_average
#print axioms MigrationGeometry.Carrier.Degree.lap_length
#print axioms MigrationGeometry.Carrier.Degree.lap_gap
