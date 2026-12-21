import Migration.Carrier.BarrierProfile

/-! # The sharp barrier inequality at every width up to a half turn -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Slice
variable (A : Slice) {f g : ℝ → ℝ} {s t x y : ℝ}

def w (s : ℝ) := weight (A.shifted s)
def travel (s : ℝ) := prim weight (A.shifted s)

theorem cw : Continuous A.w := weight_cont.comp A.shifted_cont
theorem travel_d (s : ℝ) :
    HasDerivAt A.travel (A.σ s * A.k s * A.w s) s := by
  apply ((prim_d weight_cont (A.shifted s)).comp s (A.shifted_d s)).congr_deriv
  simp only [w,mul_comm]

theorem travel_lower :
    2 * distance A.span ≤ A.total (fun s => |A.k s| * A.w s) := by
  have j : Function.Periodic A.travel (2*π) :=
    fun s => by rw [travel,travel,A.shifted_period s]
  obtain ⟨u,a,r,_⟩ := A.hasHi
  obtain ⟨v,b,l,_⟩ := A.hasLo
  have e := both_traversals j A.travel_d ((A.cs.mul A.ck).mul A.cw) a b
  have i : A.travel u = prim weight (A.span/2) := by
    rw [travel,shifted,r,mid,A.span_eq]; congr 1; ring
  have k : A.travel v = prim weight (-A.span/2) := by
    rw [travel,shifted,l,mid,A.span_eq]; congr 1; ring
  rw [i,k] at e
  have x (s : ℝ) : |A.σ s| = A.σ s := abs_of_pos (A.reg s)
  have y (s : ℝ) : |A.w s| = A.w s := abs_of_nonneg (Real.sqrt_nonneg _)
  simpa only [distance,area,abs_mul,x,y,mul_assoc,total,moment] using e

theorem barrier_bound (a : A.Horizontal) (h : A.span ≤ π) :
    barrier A.span ≤ A.energy * A.advance := by
  have r := pow_le_pow_left₀ (mul_nonneg two_pos.le (distance_nn A.span_nn)) A.travel_lower 2
  have j := A.cauchy A.ck.abs A.cw
  have g (s : ℝ) : A.w s ^2 = cos (A.shifted s) := Real.sq_sqrt (A.cos_ge h s)
  simp only [sq_abs,g] at j
  have k := mul_le_mul_of_nonneg_left (A.projected_upper a) A.energy_nn
  unfold energy at k ⊢
  unfold barrier
  linarith

end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Slice.travel_lower
#print axioms MigrationGeometry.Carrier.Slice.barrier_bound
