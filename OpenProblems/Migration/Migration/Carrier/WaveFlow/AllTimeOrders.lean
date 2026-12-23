import Migration.Carrier.WaveFlow.PhysicalEndpoint

/-! # All the fast-time estimates of (4.6) on the closed past -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
namespace Patch
open Diagonal
variable {S : Patch} {l N q : ℝ}
variable {d : Field} {ε : ℝ}
namespace Positive
variable (p : S.Positive d ε)
open Time
include p

theorem fast_height_smooth (hl : |l|<ε) (n : 1<N) (b : S.Side q) :
    ContDiffOn ℝ ∞ (S.fastHeight d l N q) (Iic 0) := by
  have i := p.inside_sample hl n b
  have a := S.fast_height_eq d (hl.le.trans p.le) n.le b
  apply ContDiffOn.congr _ a
  apply contDiffOn_const.mul
  exact contDiffOn_infty.mpr fun j =>
    ((p.smooth_height j).error.congr p.height_residual).time_smooth i

theorem fast_mass_smooth (hl : |l|<ε) (n : 1<N) (b : S.Side q) :
    ContDiffOn ℝ ∞ (S.fastMass d l N q) (Iic 0) := by
  rw [contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Iic 0)]
  refine ⟨fun _ k => (p.fast_mass_deriv hl.le n.le b k).differentiableWithinAt,?_⟩
  apply ContDiffOn.congr _ (p.fast_mass_eq hl n b)
  apply contDiffOn_const.mul
  exact contDiffOn_infty.mpr fun j =>
    (p.smooth_mass j).error.time_smooth (p.inside_sample hl n b)

theorem fast_height_uniform (j : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|<ε → ∀ N : ℝ, 1<N → ∀ q : ℝ, S.Side q → ∀ r : ℝ, r≤0 →
      |iteratedDerivWithin j (S.fastHeight d l N q) (Iic 0) r| ≤
        C * |l| * N⁻¹ * Real.exp (r/2) := by
  obtain ⟨C,c,a⟩ := (p.smooth_height j).time_error
  refine ⟨C,c,fun l h N n q b r k => ?_⟩
  have m : r∈Iic 0 := k
  have e := p.inside_sample h n b
  have u : EqOn (S.fastHeight d l N q)
      (fun y => N*sin q * Time.error (heightRHS S d) (samplePoint l N q) y) (Iic 0) :=
    fun y hy => (S.fast_height_eq d (h.le.trans p.le) n.le b hy).trans
      (congrArg (N*sin q * ·) (p.height_residual _ e y hy).symm)
  have i := zero_lt_one.trans n
  rw [iteratedDerivWithin_congr u m,
    iteratedDerivWithin_const_mul m (uniqueDiffOn_Iic 0) _
      (((p.smooth_height j).error.time_smooth e).contDiffWithinAt m),
    abs_mul,abs_mul,abs_of_pos i]
  apply (mul_le_mul (mul_le_of_le_one_right i.le (abs_sin_le_one q)) (a _ e r k)
    (abs_nonneg _) i.le).trans_eq
  simp only [samplePoint,decayFactor]
  field_simp

theorem fast_mass_uniform (j : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|<ε → ∀ N : ℝ, 1<N → ∀ q : ℝ, S.Side q → ∀ r : ℝ, r≤0 →
      |iteratedDerivWithin j (S.fastMass d l N q) (Iic 0) r| ≤
        C * |l| * N⁻¹^2 * Real.exp (r/2) := by
  cases j with
  | zero =>
    obtain ⟨C,c,a⟩ := p.physical_mass_bound
    refine ⟨C,c,fun l h N n q b r k => ?_⟩
    have i := zero_lt_one.trans n
    have u := a l h.le N n.le q b (r/N^2) (div_nonpos_of_nonpos_of_nonneg k (sq_nonneg N))
    rw [mul_div_cancel₀ _ (by positivity : N^2≠0)] at u
    rw [iteratedDerivWithin_zero]
    exact u
  | succ j =>
    obtain ⟨C,c,a⟩ := (p.smooth_mass j).time_error
    refine ⟨C,c,fun l h N n q b r k => ?_⟩
    have e := p.inside_sample h n b
    have m : r∈Iic 0 := k
    rw [iteratedDerivWithin_succ',iteratedDerivWithin_congr (p.fast_mass_eq h n b) m,
      iteratedDerivWithin_const_mul m (uniqueDiffOn_Iic 0) _
        (((p.smooth_mass j).error.time_smooth e).contDiffWithinAt m),
      abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _)]
    have s : sin q ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq q,sq_nonneg (cos q)]
    exact (mul_le_of_le_one_left (abs_nonneg _) s).trans (a _ e r k)

end Positive
end Patch
end Slow

end

/-! ## A common amplitude window and constant for the two physical errors at each fixed order -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
namespace Patch
open Diagonal
variable {S : Patch} {l N q : ℝ}
namespace Interior

/-- No amplitude loss as the required time order increases. -/
theorem all_orders {D : ℝ → ℝ} {K : Set ℝ} {d : Field} {ε : ℝ}
    (p : S.Interior D K d ε) (j : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|≤ε/2 → ∀ N : ℝ, 2≤N → ∀ q ∈ K,
      ContDiffOn ℝ ∞ (S.fastHeight d l N q) (Iic 0) ∧
      ContDiffOn ℝ ∞ (S.fastMass d l N q) (Iic 0) ∧
      ∀ r : ℝ, r≤0 →
        |iteratedDerivWithin j (S.fastHeight d l N q) (Iic 0) r| ≤
          C * |l| * N⁻¹ * Real.exp (r/2) ∧
        |iteratedDerivWithin j (S.fastMass d l N q) (Iic 0) r| ≤
          C * |l| * N⁻¹^2 * Real.exp (r/2) := by
  obtain ⟨A,a,u⟩ := p.toPositive.fast_height_uniform j
  obtain ⟨B,b,v⟩ := p.toPositive.fast_mass_uniform j
  refine ⟨max A B,a.trans_le (le_max_left ..),fun l hl N n q hq => ?_⟩
  have w := hl.trans_lt (half_lt_self p.pos)
  have i : 1<N := by linarith
  have s := p.side q hq
  refine ⟨p.toPositive.fast_height_smooth w i s,p.toPositive.fast_mass_smooth w i s,
    fun r hr => ⟨?_,?_⟩⟩
  · apply (u l w N i q s r hr).trans
    gcongr
    exact le_max_left _ _
  · apply (v l w N i q s r hr).trans
    gcongr
    exact le_max_right _ _

end Interior
end Patch
end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Positive.fast_mass_smooth
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Positive.fast_height_uniform
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Positive.fast_mass_uniform
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Interior.all_orders
