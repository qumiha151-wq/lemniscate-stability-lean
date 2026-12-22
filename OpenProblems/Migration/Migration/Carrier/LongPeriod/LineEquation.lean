import Migration.Carrier.LongPeriod.PhysicalEquation

/-! # The integrated long-period equation and its exact residual -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
variable {A B d a b σ : ℝ} {c : ℝ × ℝ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Scale a b E}
  (h : Rate c A B d) (g : Clock A B a b σ) (T : Times S)
variable [CompleteSpace E] {f z : ℤ → ℤ → E} {y : ℤ → ℤ → Paths a b}

theorem line_equation (p : 0 < N) (u : |waveNo N r| ≤ 1)
    (e : Frozen.Equation h g T (waveNo N r) f y z)
    (s : Mixed wt (j+4) wt j f) (t : Mixed wt (j+4) wt j z)
    (w : Mixed wt (j+4) wt j y) (v : Mixed wt (j+4) wt (j+4) (Frozen.pathValue S y)) :
    (∀ q, Evolves (fold N r y q) (S.into (fold N r z q))) ∧
    lhs h g T N (fold N r y) (fold N r z) = fold N r f + defect h g T N r y := by
  refine ⟨line_evolves N r S w t (fun m l => (e.1 m l).1),?_⟩
  funext q
  have a : times h g T (physical N (S.out ∘ fold N r y)) q =
      fold N r f q - fold N r z q + defect h g T N r y q :=
    (physical_product h g T p u e s t w v q).tsum_eq
  rw [lhs,Pi.add_apply,a,← add_assoc,add_sub_cancel,Pi.add_apply]

def factor (j : ℕ) (C : ℝ) := C * (2^j * mom shiftKernel j)

theorem factor_nn {C : ℝ} (u : 0 ≤ C) (j : ℕ) : 0 ≤ factor j C :=
  mul_nonneg u (mul_nonneg (by positivity) (shift_major _).nonneg)

theorem defect_bound (p : 0 < N) (u : |waveNo N r| ≤ 1)
    (v : Mixed wt (j+4) wt (j+4) (Frozen.pathValue S y))
    {C : ℝ} (b : orderNorm wt j (h.multiplier g) ≤ C) :
    OrderSum (weight N) j (defect h g T N r y) ∧
      orderNorm (weight N) j (defect h g T N r y) ≤
        (N:ℝ)⁻¹ * factor j C * mixedNorm wt (j+4) wt (j+4) (Frozen.pathValue S y) := by
  obtain ⟨d,l⟩ := lower_fast v (show j+3 ≤ j+4 by omega)
  obtain ⟨s,t⟩ := physical_error p u d
  obtain ⟨_,a,w⟩ := times_bound h g T p s
  have k := (factor_nn (zero_le_one : (0:ℝ) ≤ 1) j)
  rw [factor,one_mul] at k
  have m := t.trans (mul_le_mul_of_nonneg_left l (mul_nonneg (by positivity) k))
  have o := (norm_nn (fun i => (wt_pos i).le) _ _).trans b
  exact ⟨a,w.trans ((mul_le_mul b m (norm_nn (long_weight _).nn _ _) o).trans_eq
    (by unfold factor; ring))⟩

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.line_equation
#print axioms MigrationGeometry.Carrier.LongPeriod.defect_bound
