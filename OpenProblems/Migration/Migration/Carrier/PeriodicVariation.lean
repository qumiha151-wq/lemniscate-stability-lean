import Migration.Carrier.AngularProjection

/-! # A global variation estimate counting both traversals of the angle interval -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {a b c d x y f g : ℝ → ℝ} {s t : ℝ}

theorem both_traversals (q : Function.Periodic f (2*π))
    (d : ∀ s, HasDerivAt f (g s) s) (c : Continuous g)
    (a : s ∈ cell) (b : t ∈ cell) : 2 * (f s - f t) ≤ area (2*π) g := by
  let u := prim (fun s => |g s|)
  have m (r : ℝ) := prim_d c.abs r
  have h : Monotone (fun r => u r + f r) := by
    apply monotone_of_deriv_nonneg (fun r => ((m r).add (d r)).differentiableAt)
    intro r
    change 0 ≤ deriv (u + f) r
    rw [((m r).add (d r)).deriv]
    linarith [neg_le_abs (g r)]
  have j : Monotone (fun r => u r - f r) := by
    apply monotone_of_deriv_nonneg (fun r => ((m r).sub (d r)).differentiableAt)
    intro r
    change 0 ≤ deriv (u - f) r
    rw [((m r).sub (d r)).deriv]
    exact sub_nonneg.mpr (le_abs_self _)
  have z : f (2*π) = f 0 := by simpa only [zero_add] using q 0
  have v : u 0 = 0 := prim_zero _
  change 2 * (f s - f t) ≤ u (2*π)
  rcases le_total s t with l|l
  · linarith [h l,j a.1,j b.2]
  linarith [j l,h b.1,h a.2]

namespace Slice
variable (A : Slice)

theorem variation : 2 * A.span ≤ A.total (fun s => |A.k s|) := by
  obtain ⟨u,a,r,_⟩ := A.hasHi
  obtain ⟨v,b,l,_⟩ := A.hasLo
  have e := both_traversals A.pt A.dt (A.cs.mul A.ck) a b
  rw [r,l,← A.span_eq] at e
  have d (s : ℝ) : |A.σ s| = A.σ s := abs_of_pos (A.reg s)
  simpa only [area,Pi.mul_apply,abs_mul,d,total,moment] using e

theorem span_square : 4*A.span^2 ≤ 2*A.energy*A.len := by
  have r := pow_le_pow_left₀ (mul_nonneg two_pos.le A.span_nn) A.variation 2
  have b := A.mean_square A.ck.abs
  simp only [sq_abs] at b
  unfold energy
  linarith

end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.both_traversals
#print axioms MigrationGeometry.Carrier.Slice.span_square
