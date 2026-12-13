import Migration.VariationJets

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

variable {H : ℝ} {n : ℕ} {F G : Family}

theorem Regular.const (H a : ℝ) : Regular H (fun _ _ => a) :=
  ⟨fun _ => ContinuousMap.const _ a,contDiff_const,fun _ _ => rfl⟩

theorem Regular.add (p : Regular H F) (q : Regular H G) :
    Regular H (fun z t => F z t + G z t) := by
  obtain ⟨U,su,eu⟩ := p
  obtain ⟨V,sv,ev⟩ := q
  refine ⟨fun z => U z + V z,su.add sv,?_⟩
  intro z t
  exact congrArg₂ (fun a b : ℝ => a + b) (eu z t) (ev z t)

theorem Regular.sub (p : Regular H F) (q : Regular H G) :
    Regular H (fun z t => F z t - G z t) := by
  obtain ⟨U,su,eu⟩ := p
  obtain ⟨V,sv,ev⟩ := q
  refine ⟨fun z => U z - V z,su.sub sv,?_⟩
  intro z t
  exact congrArg₂ (fun a b : ℝ => a - b) (eu z t) (ev z t)

theorem Regular.mul (p : Regular H F) (q : Regular H G) :
    Regular H (fun z t => F z t * G z t) := by
  obtain ⟨U,su,eu⟩ := p
  obtain ⟨V,sv,ev⟩ := q
  refine ⟨fun z => U z * V z,su.mul sv,?_⟩
  intro z t
  exact congrArg₂ (fun a b : ℝ => a * b) (eu z t) (ev z t)

theorem Jets.down (p : Jets H (n+1) F) : Jets H n F := by
  induction n generalizing F with
  | zero => exact p.regular
  | succ k ih =>
    obtain ⟨s,D,r,d⟩ := p
    exact ⟨s,D,r,ih d⟩

theorem Jets.const (H : ℝ) (n : ℕ) (a : ℝ) : Jets H n (fun _ _ => a) := by
  induction n generalizing a with
  | zero => exact Regular.const H a
  | succ n ih => exact ⟨Regular.const H a,fun _ _ => 0,fun _ t _ => hasDerivAt_const t a,ih 0⟩

theorem Jets.add (p : Jets H n F) (q : Jets H n G) : Jets H n (fun z t => F z t+G z t) := by
  induction n generalizing F G with
  | zero => exact p.regular.add q.regular
  | succ n ih =>
    obtain ⟨s,A,r,d⟩ := p
    obtain ⟨l,B,u,e⟩ := q
    exact ⟨s.add l,fun z t => A z t+B z t,
      fun z t ht => (r z t ht).add (u z t ht),ih d e⟩

theorem Jets.sub (p : Jets H n F) (q : Jets H n G) : Jets H n (fun z t => F z t-G z t) := by
  induction n generalizing F G with
  | zero => exact p.regular.sub q.regular
  | succ n ih =>
    obtain ⟨s,A,r,d⟩ := p
    obtain ⟨l,B,u,e⟩ := q
    exact ⟨s.sub l,fun z t => A z t-B z t,
      fun z t ht => (r z t ht).sub (u z t ht),ih d e⟩

theorem Jets.mul (p : Jets H n F) (q : Jets H n G) : Jets H n (fun z t => F z t*G z t) := by
  induction n generalizing F G with
  | zero => exact p.regular.mul q.regular
  | succ n ih =>
    have dp := p.down
    have dq := q.down
    obtain ⟨s,A,r,d⟩ := p
    obtain ⟨l,B,u,e⟩ := q
    exact ⟨s.mul l,fun z t => A z t*G z t+F z t*B z t,
      fun z t ht => (r z t ht).mul (u z t ht),(ih d dq).add (ih dp e)⟩

theorem Jets.pow (p : Jets H n F) (m : ℕ) : Jets H n (fun z t => F z t^m) := by
  induction m with
  | zero => simp only [pow_zero]; exact Jets.const H n 1
  | succ m ih => simp only [pow_succ];exact ih.mul p

theorem Jets.div_const (p : Jets H n F) (c : ℝ) : Jets H n (fun z t => F z t/c) := by
  simp only [div_eq_mul_inv]
  exact p.mul (Jets.const H n c⁻¹)

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Jets.pow
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Jets.mul
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Jets.div_const
