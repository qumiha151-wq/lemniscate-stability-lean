import Migration.ClockworkMotion

open Set
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open Flow

private theorem moving_point {f : ℝ → ℝ → ℝ} {q : ℝ → ℝ} {t b u v : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t,q t)) (dq : HasDerivAt q b t)
    (dt : HasDerivAt (fun s => f s (q t)) u t) (dx : HasDerivAt (f t) v (q t)) :
    HasDerivAt (fun s => f s (q s)) (u + b * v) t := by
  let D := fderiv ℝ (Function.uncurry f) (t,q t)
  have h : HasFDerivAt (Function.uncurry f) D (t,q t) := hf.hasFDerivAt
  have ht : D (1,0) = u := by
    rw [← dt.deriv]
    exact (deriv_time_eq_partialTime hf).symm
  have hx : D (0,1) = v := by
    rw [← dx.deriv]
    exact (deriv_space_eq_partialSpace hf).symm
  have pair : HasDerivAt (fun s => (s,q s)) (1,b) t := (hasDerivAt_id t).prodMk dq
  apply (h.comp_hasDerivAt t pair).congr_deriv
  rw [show ((1,b) : ℝ × ℝ) = (1,0) + b • (0,1) by ext <;> simp,
    map_add, map_smul, ht, hx, smul_eq_mul]

/-- Shifting the parameter at the negative tangential speed of the base
point leaves only the difference of the two tangential velocities. -/
theorem shift_rate {I : Set ℝ} (C : SmoothPeriodicImmersion I) {t : ℝ} (ht : t ∈ I)
    {r θ : ℝ → ℝ} {d k : ℝ} (hr : HasDerivAt r d t)
    (un : ∀ x, speed (C.position t) x = r t)
    (hθ : HasDerivAt θ (-(C.frameTangential t 0)/r t) t) (x : ℝ) :
    HasDerivAt (fun s => r s/k * curvature (C.position s) (x+θ s))
      (let z := x+θ t
       let κ := curvature (C.position t) z
       d/k*κ + r t/k*(scalarArcJet (C.position t) (C.frameNormal t) 2 z +
         κ^2*C.frameNormal t z +
         (C.frameTangential t z-C.frameTangential t 0)*curvatureGradient (C.position t) z)) t := by
  let z := x + θ t
  have op := C.time_open.prod (isOpen_univ : IsOpen (univ : Set ℝ))
  have df : DifferentiableAt ℝ (Function.uncurry (fun s => curvature (C.position s))) (t,z) :=
    (C.curvature_joint_smooth.differentiableOn (by simp) (t,z) ⟨ht, mem_univ _⟩).differentiableAt
      (op.mem_nhds ⟨ht, mem_univ _⟩)
  have dt := motion_curvature C ht (Z := C.frameNormal t) (W := C.frameTangential t)
    (fun _ => rfl) (fun _ => rfl) z
  have dx := curvature_hasDerivAt (C.position_slice_smooth ht) (C.immersion t ht) z
  rw [un] at dx
  have h := moving_point (f := fun s => curvature (C.position s))
    (q := fun s => x + θ s) df (hθ.const_add x) dt dx
  have nz : r t ≠ 0 := by rw [← un z]; exact (speed_pos (C.immersion t ht) z).ne'
  rw [← mul_assoc (-(C.frameTangential t 0) / r t) (r t), div_mul_cancel₀ _ nz] at h
  apply ((hr.div_const k).mul h).congr_deriv
  dsimp only [z]
  ring

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.shift_rate
