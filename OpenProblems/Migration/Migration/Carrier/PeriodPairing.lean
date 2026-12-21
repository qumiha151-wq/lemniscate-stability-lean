import Migration.Carrier.GreenIdentity

/-! # Cauchy inequalities for the unnormalized cell inner product -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {a b c d x y f g : ℝ → ℝ} {s t : ℝ}


def mass (f : ℝ → ℝ) := moment f f

theorem mass_nn (f : ℝ → ℝ) : 0 ≤ mass f :=
  intervalIntegral.integral_nonneg period_pos.le fun _ _ => mul_self_nonneg _

theorem mass_pos (c : Continuous f) (q : Function.Periodic f (2*π)) (n : f ≠ 0) :
    0 < mass f := by
  apply intervalIntegral.integral_pos period_pos (c.mul c).continuousOn
    (fun _ _ => mul_self_nonneg _)
  obtain ⟨r,h⟩ := Function.ne_iff.mp n
  obtain ⟨s,u,e⟩ := q.exists_mem_Ico period_pos r 0
  rw [zero_add] at u
  exact ⟨s,Ico_subset_Icc_self u,by rw [Pi.mul_apply,← e]; exact mul_self_pos.mpr h⟩

theorem mixed_pair (ca : Continuous a) (cb : Continuous b)
    (cf : Continuous f) (cg : Continuous g) (x y u v : ℝ) :
    moment (fun s => x*a s + y*b s) (fun s => u*f s + v*g s) =
      x*(u*moment a f + v*moment a g) + y*(u*moment b f + v*moment b g) := by
  rw [moment_comm,moment_mix (g := fun s => u*f s + v*g s) ((continuous_const.mul cf).add (continuous_const.mul cg)) ca cb,
    moment_comm _ a,moment_comm _ b,moment_mix ca cf cg,moment_mix cb cf cg]

theorem mass_mix (cf : Continuous f) (cg : Continuous g) (x y : ℝ) :
    mass (fun s => x*f s + y*g s) =
      x^2 * mass f + 2*x*y*moment f g + y^2 * mass g := by
  unfold mass
  rw [mixed_pair cf cg cf cg,moment_comm g f]
  ring

theorem disc {A B C : ℝ} (h : ∀ x y : ℝ, 0 ≤ x^2*A + 2*x*y*B + y^2*C) :
    B^2 ≤ A*C := by
  have n : 0 ≤ A := by simpa using h 1 0
  rcases n.eq_or_lt with z | z
  · rw [← z] at h ⊢
    have m := h (-(C+1)/2) B
    nlinarith
  have m := h (-B) A
  apply le_of_mul_le_mul_left _ z
  linarith

theorem moment_sq (cf : Continuous f) (cg : Continuous g) :
    moment f g ^ 2 ≤ mass f * mass g :=
  disc fun x y => (mass_mix cf cg x y) ▸ mass_nn _

theorem area_sq (cf : Continuous f) :
    area (2*π) f ^ 2 ≤ (2*π) * mass f := by
  have h := moment_sq (continuous_const (y := (1:ℝ))) cf.abs
  simpa only [area,mass,moment,prim,one_mul,abs_mul_abs_self,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] using h

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.mass_mix
#print axioms MigrationGeometry.Carrier.disc
#print axioms MigrationGeometry.Carrier.moment_sq
#print axioms MigrationGeometry.Carrier.area_sq
