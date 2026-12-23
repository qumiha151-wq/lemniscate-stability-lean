import Migration.Carrier.WaveFlow.TemporalClosure

/-! # Uniform quadratic gains for all one-sided time derivatives -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
namespace Slow
namespace Time
open Frequency
open scoped BoundedContinuousFunction
open Axis
variable {b : Box} {z : Space} {f g : Fn} {r : ℝ}

def error (f : Fn) : Fn := linear f - f

theorem step_line (z : Space) (h : ℝ) (a : Basic b f) (e : b.inside z)
    (i : |h|≤|z.1.2.1|) (k : r≤0) :
    HasDerivAt (fun y => f (Axis.step.move z y) r) (Axis.step.diff f (Axis.step.move z h) r) h :=
  a.partial_rule Axis.step (Axis.step.move z h) ⟨e.1,i.trans_lt e.2.1,e.2.2⟩ r k

theorem Basic.error_bound (a : Basic b f) :
    ∃ C : ℝ, 0<C ∧ ∀ z, b.inside z → ∀ r : ℝ, r≤0 →
      |error f z r| ≤ C * |z.1.1| * z.1.2.1^2 * decayFactor r := by
  have d := a.diff Axis.step
  obtain ⟨C,c,w⟩ := (d.diff Axis.step).bound
  refine ⟨C,c,fun z e r k => ?_⟩
  let h := z.1.2.1
  let I := Icc (-|h|) |h|
  let L := C * |z.1.1| * decayFactor r
  have p : 0≤L := mul_nonneg (by positivity) (scale_pos _).le
  have m : (0:ℝ)∈I := abs_le.mp (by simp)
  have n : h∈I := abs_le.mp le_rfl
  have A (y : ℝ) (i : y∈I) := step_line z y d e (abs_le.mpr i) k
  have B (y : ℝ) (i : y∈I) :
      ‖Axis.step.diff f (Axis.step.move z y) r - Axis.step.diff f (Axis.step.move z 0) r‖ ≤
        L * |h| := by
    have u := (convex_Icc (-|h|) |h|).norm_image_sub_le_of_norm_deriv_le
      (f:=fun v => Axis.step.diff f (Axis.step.move z v) r) (C:=L)
      (fun v hv => (A v hv).differentiableAt) (fun v hv => by
        rw [(A v hv).deriv,Real.norm_eq_abs]
        exact w (Axis.step.move z v) ⟨e.1,(abs_le.mpr hv).trans_lt e.2.1,e.2.2⟩ r k)
      m i
    rw [sub_zero,Real.norm_eq_abs y] at u
    exact u.trans (mul_le_mul_of_nonneg_left (abs_le.mpr i) p)
  have u := affine_bound (convex_Icc (-|h|) |h|)
    (fun v hv => step_line z v a e (abs_le.mpr hv) k) B m n
  rw [sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at u
  have q : Axis.step.move z h = z := rfl
  rw [q,sub_sub,abs_sub_comm] at u
  apply u.trans_eq
  unfold L h
  rw [mul_assoc _ |z.1.2.1|,←pow_two,sq_abs]
  ring

end Time
end Slow

end

/-! ## The same quadratic gain after every available time derivative including the endpoint -/

section
namespace Slow
namespace Time
open Frequency
open scoped BoundedContinuousFunction
open Axis
variable {b : Box} {z : Space} {f g : Fn} {r : ℝ}
variable {n : ℕ}

theorem Evolves.within (d : Evolves b f g) (u : Basic b f) (v : Basic b g)
    (e : b.inside z) : EqOn (derivWithin (f z) (Iic 0)) (g z) (Iic 0) :=
  fun _ k => (d.closed u v e k).derivWithin (uniqueDiffOn_Iic 0 _ k)

theorem Basic.linear (u : Basic b f) : Basic b (Time.linear f) :=
  u.fixed.add ((u.diff Axis.step).fixed.scale contDiff_snd.fst)

theorem Basic.error (u : Basic b f) : Basic b (Time.error f) := u.linear.sub u

theorem Evolves.error (h : Evolves b f g) (u : Basic b f) (v : Basic b g) :
    Evolves b (Time.error f) (Time.error g) :=
  fun z e r k => ((h.linear u v) z e r k).sub (h z e r k)

theorem Regular.error (h : Regular b n f) : Regular b n (Time.error f) := h.linear.sub h

theorem Regular.time_smooth (h : Regular b n f) (e : b.inside z) :
    ContDiffOn ℝ n (f z) (Iic 0) := by
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ k => h.basic.past e k
  | succ n ih =>
    obtain ⟨u,g,v,d⟩ := h
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Iic 0)]
    exact ⟨fun _ k => (d.closed u v.basic e k).differentiableWithinAt,by simp,
      (ih v).congr (d.within u v.basic e)⟩

theorem Regular.represent (h : Regular b n f) :
    ∃ g, Basic b g ∧ ∀ z, b.inside z →
      EqOn (iteratedDerivWithin n (f z) (Iic 0)) (g z) (Iic 0) ∧
      EqOn (iteratedDerivWithin n (Time.error f z) (Iic 0)) (Time.error g z) (Iic 0) := by
  induction n generalizing f with
  | zero =>
    exact ⟨f,h.basic,fun _ _ => by simp [EqOn]⟩
  | succ n ih =>
    obtain ⟨u,g,v,d⟩ := h
    obtain ⟨G,a,i⟩ := ih v
    refine ⟨G,a,fun z e => ?_⟩
    rw [iteratedDerivWithin_succ',iteratedDerivWithin_succ']
    have w := d.error u v.basic
    exact ⟨(iteratedDerivWithin_congr (d.within u v.basic e)).trans (i z e).1,
      (iteratedDerivWithin_congr (w.within u.error v.basic.error e)).trans (i z e).2⟩

theorem Regular.time_bound (h : Regular b n f) :
    ∃ C : ℝ, 0<C ∧ ∀ z, b.inside z → ∀ r : ℝ, r≤0 →
      |iteratedDerivWithin n (f z) (Iic 0) r| ≤ C * |z.1.1| * decayFactor r := by
  obtain ⟨g,a,w⟩ := h.represent
  obtain ⟨C,c,u⟩ := a.bound
  exact ⟨C,c,fun z e r k => by rw [(w z e).1 (show r∈Iic 0 from k)]; exact u z e r k⟩

theorem Regular.time_error (h : Regular b n f) :
    ∃ C : ℝ, 0<C ∧ ∀ z, b.inside z → ∀ r : ℝ, r≤0 →
      |iteratedDerivWithin n (Time.error f z) (Iic 0) r| ≤
        C * |z.1.1| * z.1.2.1^2 * decayFactor r := by
  obtain ⟨g,a,w⟩ := h.represent
  obtain ⟨C,c,u⟩ := a.error_bound
  exact ⟨C,c,fun z e r k => by rw [(w z e).2 (show r∈Iic 0 from k)]; exact u z e r k⟩

end Time
end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Time.Basic.error_bound
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Time.Regular.time_smooth
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Time.Regular.time_bound
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Time.Regular.time_error
