import Migration.Carrier.Ordinary.AngularHorizon
import Migration.ContinuationGlobal

/-! # Arclength coordinates and a smooth lift in any winding class -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Ordinary

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}

open Flow RestartDuhamel.MaterialGauge
variable {γ : ℝ → ℂ} {n : ℤ} {u v a b : ℝ → ℝ} {P : ℝ} {Z : ℝ → ℝ → ℂ} {z₀ : ℂ}

theorem direction_shift (x : ℝ) (n : ℤ) : direction (x + n*period) = direction x := by
  unfold direction period
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_mul,
    Complex.ofReal_ofNat,add_mul,Complex.exp_add,mul_assoc (n:ℂ),
    Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem index_of_direction (e : direction x = direction z) :
    ∃ n : ℤ, x-z = n*period := by
  obtain ⟨n,d⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
  refine ⟨n,?_⟩
  have j := congrArg Complex.im d
  norm_num [Complex.mul_im,Complex.mul_re] at j
  unfold period
  linarith only [j]

theorem turn_lift {J : Set ℝ} (D : SmoothPeriodicImmersion J)
    (conn : OrdConnected J) (ht : t ∈ J) :
    ∃ (n : ℤ) (u : ℝ → ℝ), ContDiff ℝ ∞ u ∧ (∀ x, u (x + D.period) = u x + n*period) ∧
      ∀ x, Flow.tangent (D.position t) x = direction (u x) := by
  let T := Flow.tangent (D.position t) 0
  have l : ‖T‖ = 1 := Flow.tangent_unit (D.immersion t ht) 0
  have e : T = direction (Complex.arg T) := by
    simpa only [l,Complex.ofReal_one,one_mul,direction] using (Complex.norm_mul_exp_arg_mul_I T).symm
  let u := MaterialAngle.angle D t (Complex.arg T) t
  have lift : ∀ x, Flow.tangent (D.position t) x = direction (u x) :=
    MaterialAngle.angle_lifts D conn ht e ht
  have p := tangent_periodic (D.position_slice_smooth ht) (D.periodic t ht)
  obtain ⟨n,h⟩ := index_of_direction ((lift _).symm.trans ((p 0).trans (lift 0)))
  refine ⟨n,u,joint_smooth_space_slice (MaterialAngle.angle_smooth D conn ht _) ht,?_,lift⟩
  intro x
  have i (x : ℝ) : u (x+D.period)-u x = ∫ y in 0..D.period, MaterialAngle.density D t y :=
    MaterialAngle.angle_jump D conn ht ht _ x
  linarith only [i x,i 0,h]

end

/-! ## Arclength data for any smooth periodic immersion -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}

open Flow RestartDuhamel.MaterialGauge
variable {γ : ℝ → ℂ} {n : ℤ} {u v a b : ℝ → ℝ} {P : ℝ} {Z : ℝ → ℝ → ℂ} {z₀ : ℂ}

structure Prepared (γ : ℝ → ℂ) (n : ℤ) (r : ℝ) (f : ℝ → ℝ) : Prop where
  periodic : Function.Periodic γ PhysicalModes.period
  pos : 0 < r
  cycle : Function.Periodic f PhysicalModes.period
  smooth : ContDiff ℝ ∞ f
  tangent : ∀ x, HasDerivAt γ ((r:ℂ)*direction (angle n f x)) x

theorem Prepared.closed (p : Prepared γ n r f) : ClosedAngle r (angle n f) := by
  have c : Continuous (fun x => (r:ℂ)*direction (angle n f x)) :=
    continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (smooth_angle n p.smooth).continuous).mul continuous_const))
  unfold ClosedAngle
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p.tangent x) (c.intervalIntegrable ..),
    show γ PhysicalModes.period = γ 0 by simpa using p.periodic 0,sub_self]

theorem prepare (hP : 0 < P) (per : Function.Periodic γ P)
    (sm : ContDiff ℝ ∞ γ) (reg : ∀ s, deriv γ s ≠ 0) :
    ∃ L : ℝ → ℝ, Function.Surjective L ∧ ContDiff ℝ ∞ L ∧ (∀ s,0 < deriv L s) ∧
      (∀ s,L (s+PhysicalModes.period) = L s+P) ∧
      ∃ n r f, Prepared (γ ∘ L) n r f := by
  let D : SmoothPeriodicImmersion (univ : Set ℝ) := {
    time_open := isOpen_univ
    period := P
    period_pos := hP
    position := fun _ => γ
    joint_smooth := sm.comp_contDiffOn contDiffOn_snd
    periodic := fun _ _ => per
    immersion := fun _ _ => reg }
  let Q := uniformMap D PhysicalModes.period_pos
  have ht := mem_univ (0:ℝ)
  obtain ⟨n,u,du,ju,tu⟩ := turn_lift D inferInstance ht
  let L := Q.q 0
  let f := fun x => u (L x) - n*x
  have dL : ContDiff ℝ ∞ L := joint_smooth_space_slice Q.smooth ht
  have shift := Q.degreeOne 0 ht
  have df : ContDiff ℝ ∞ f := (du.comp dL).sub (contDiff_const.mul contDiff_id)
  have pf : Function.Periodic f PhysicalModes.period := fun s => by
    change u (Q.q 0 (s+Q.period)) - n * (s+PhysicalModes.period) = u (Q.q 0 s) - n*s
    rw [shift,ju]
    ring
  have cper : Function.Periodic (γ ∘ L) PhysicalModes.period := Q.reparam.periodic 0 ht
  let ρ := uniformRadius D PhysicalModes.period 0
  have pos : 0<ρ := uniformRadius_pos D ht PhysicalModes.period_pos
  refine ⟨L,uniformLabel_onto D PhysicalModes.period_pos ht,dL,Q.positive 0 ht,shift,
    n,ρ,f,⟨cper,pos,pf,df,?_⟩⟩
  intro s
  have e := position_hasDerivAt (Q.reparam.position_slice_smooth ht) (Q.reparam.immersion 0 ht) s
  rw [uniformMap_speed D PhysicalModes.period_pos ht, Q.tangent_eq ht] at e
  change HasDerivAt (γ ∘ L) (ρ • Flow.tangent γ (L s)) s at e
  have eq : tangent γ (L s)=direction (angle n f s) := by
    simp only [angle,f,sub_add_cancel]
    exact tu (L s)
  rwa [eq,Complex.real_smul] at e

end

end Ordinary

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Ordinary.turn_lift
#print axioms MigrationGeometry.Carrier.Ordinary.Prepared.closed
#print axioms MigrationGeometry.Carrier.Ordinary.prepare
