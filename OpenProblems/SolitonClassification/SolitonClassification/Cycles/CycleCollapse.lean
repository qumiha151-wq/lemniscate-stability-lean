import SolitonClassification.Cycles.EndpointCycles

/-! # A square-zero displacement at infinity collapses all sufficiently late finite cycles -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [ProperSpace E] {F : P × E → Family.Data E} {a : P} {z : E}
    {p : ℕ → P} {k : ℕ → Index} {x : ℕ → ℕ → E}
    (s : ContDiffAt ℝ ∞ F (a,z)) (f : F (a,z) ⊤=z)
    (u : Tendsto p atTop (𝓝 a)) (v : Tendsto k atTop (𝓝 ⊤))
    (l : Tendsto (fun n => x n 0) atTop (𝓝 z))
    (step : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 z) →
      ∀ᶠ n in atTop, x n (i+1)=F (p n,x n i) (k n))

include s f u v l step

omit s f u v l step [ProperSpace E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem times_mod {d : ℕ} {g : ℕ → E} (b : Function.Periodic g d) (i j : ℕ) :
    g (i%d+j)=g (i+j) := by
  have w := b.nsmul (i/d) (i%d+j)
  rwa [smul_eq_mul,Nat.mul_comm (i/d),add_right_comm,Nat.mod_add_div,eq_comm] at w

theorem collapse {d : ℕ} (b : 0<d) (c : ∀ n, Function.Periodic (x n) d)
    (h : ∀ y, linearPart F (a,z) ⊤ (linearPart F (a,z) ⊤ y-y)=linearPart F (a,z) ⊤ y-y) :
    ∀ᶠ n in atTop, x n 1=x n 0 := by
  let A := linearPart F (a,z) ⊤
  let N := A-ContinuousLinearMap.id ℝ E
  have sq0 (y : E) : N (N y)=0 := sub_eq_zero.mpr (h y)
  let C := (d:ℝ)*(1+d*‖N‖)
  have cp : 0<C := by unfold C;positivity
  let η := (1/2:ℝ)/C
  have i : 0<η := by unfold η;positivity
  have r : C*η<1 := by rw [show C*η=1/2 from mul_div_cancel₀ _ cp.ne'];norm_num
  have y := (Finset.eventually_all (Finset.range d)).mpr
    (fun j _ => increments s f u v l step i j)
  filter_upwards [y] with n m
  have est (j : ℕ) : ‖(x n (j+2)-x n (j+1))-(x n (j+1)-x n j)-N (x n (j+1)-x n j)‖≤
      η*‖x n (j+1)-x n j‖+0 := by
    have q := m (j%d) (Finset.mem_range.mpr (Nat.mod_lt j b))
    rw [times_mod (c n),times_mod (c n),show x n (j%d)=x n j from times_mod (c n) j 0] at q
    rw [add_zero,show N (x n (j+1)-x n j)=A (x n (j+1)-x n j)-(x n (j+1)-x n j) from rfl,
      sub_sub_sub_cancel_right]
    exact q
  have k := shear_cycle_bound b (x n) (c n) N sq0 i.le r le_rfl est 0
  rw [mul_zero] at k
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (nonpos_of_mul_nonpos_right k (sub_pos.mpr r)))

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.collapse
