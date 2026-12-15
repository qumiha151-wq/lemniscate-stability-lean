import Migration.SpectralCapSum

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed ExactInitial.Packed.Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Lane
open Polynomial

def ready (w : ℕ) (s : Stats) := decide ((s.deg+1)*s.cap < 2^w)
def charge (w : ℕ) (s : Stats) := absSum w (s.deg+1) s.val
def ok (w : ℕ) (s : StatsPair) := ready w s.1 && ready w s.2
def total (w : ℕ) (s : StatsPair) := charge w s.1+charge w s.2

theorem coeff_sum (w : ℕ) (p : Expr) (h : ready w (summary (w+1) p) = true) :
    charge w (summary (w+1) p) =
      ∑ j ∈ Finset.range (p.bounds.1+1), (p.poly.coeff j).natAbs := by
  have b : (p.bounds.1+1)*p.bounds.2 < 2^w := of_decide_eq_true h
  have t : p.bounds.2 < 2^w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) b
  have g : (∑ j ∈ Finset.range (p.bounds.1+1), (p.poly.coeff j).natAbs) < radix w-1 := by
    apply lt_of_le_of_lt (Finset.sum_le_sum (fun j _ => p.bounded.coeff_le j))
    rw [Finset.sum_const,Finset.card_range,smul_eq_mul,radix_eq]
    omega
  have d := p.bounded.degree_le
  change absSum w (p.bounds.1+1) (p.bitPack (w+1)) = _
  rw [Expr.bitPack_eq,←Expr.pack_eq,←show (radix w:ℤ) = 2^(w+1) by simp [radix],
    eval_eq_sum_range' (show p.poly.natDegree < p.bounds.1+1 by omega)]
  exact abs_sum (fun i _ => (p.bounded.coeff_le i).trans_lt t) g

theorem charge_bound {w : ℕ} {p : Expr} (h : ready w (summary (w+1) p) = true) (x : ℝ) :
    ‖p.value x‖ ≤ (charge w (summary (w+1) p):ℝ) := by
  have d := p.bounded.degree_le
  rw [coeff_sum _ _ h,Expr.value,aeval_eq_sum_range' (show p.poly.natDegree < p.bounds.1+1 by omega),
    Nat.cast_sum]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [zsmul_eq_mul,norm_mul,norm_pow,carrier_unit,one_pow,mul_one,
    Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs]

theorem total_bound {w : ℕ} {p : Pair} (h : ok w (summaryPair (w+1) p) = true)
    (k : ℤ) (x : ℝ) :
    ‖evalAt k p x‖ ≤ (total w (summaryPair (w+1) p):ℝ) := by
  obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp h
  rw [evalAt,norm_mul,carrier_unit,one_mul,pairValue,total,Nat.cast_add]
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_I,mul_one]
  exact add_le_add (charge_bound (p:=p.1) s x) (charge_bound (p:=p.2) t x)

end Lane

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.Lane.coeff_sum
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.Lane.total_bound
