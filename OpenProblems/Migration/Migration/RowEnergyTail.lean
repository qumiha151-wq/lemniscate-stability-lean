import Migration.RowEnergyNorm
import Migration.RowEnergyParseval

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded ExactInitial.Packed.Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def charge (t : Table) := Nat.sqrt (2*t.energy)+1

theorem rms_row (t : Table) (h : ordered t = true) :
    rms (realPart t) ≤ (charge t:ℝ) := by
  have a : (2:ℝ)*t.energy < (charge t:ℝ)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (2*t.energy)
  have c : rms (realPart t)^2 = 2*(t.energy:ℝ) := by
    rw [square (SpectralCap.smooth t).continuous,parseval t h,
      mul_div_cancel_left₀ _ period_pos.ne']
  nlinarith only [a,c,show 0 ≤ (charge t:ℝ) by positivity]

variable (p : Arc) (n : ℕ)

def accepts := ordered (jet p.l n) && ordered (jet p.r n) &&
  Fast.all (fun j : Fin p.tail.length => ordered (jet (p.tail.get j) n))

def tail := ∑ j : Fin p.tail.length, 4*charge (jet (p.tail.get j) n)
def budget := max (charge (jet p.l n)) (charge (jet p.r n)) + tail p n

theorem size {s : ℝ} (hs : s ∈ Icc 0 1) (j : Fin p.tail.length) :
    |p.weight s j| ≤ 4 := by
  have e := abs_weight j.val (show |1-2*s|≤1 from abs_le.mpr
    ⟨by linarith only [hs.2],by linarith only [hs.1]⟩)
  rw [Arc.weight,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [e]

theorem tail_cap {s : ℝ} (hs : s ∈ Icc 0 1) (h : accepts p n = true) :
    rms (fun x => ∑ j : Fin p.tail.length, p.weight s j * realPart (jet (p.tail.get j) n) x) ≤
      (tail p n:ℝ) := by
  simp only [accepts,Bool.and_eq_true,Fast.all_iff] at h
  rw [tail,Nat.cast_sum]
  apply (sum (fun j x => p.weight s j * realPart (jet (p.tail.get j) n) x)
    (fun _ => continuous_const.mul (SpectralCap.smooth _).continuous)).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [scale,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul (size p hs j) (rms_row _ (h.2 j)) (nonneg _) (by norm_num)

theorem cap {s : ℝ} (hs : s ∈ Icc 0 1) (h : accepts p n = true) :
    rms (p.row n s) ≤ (budget p n:ℝ) := by
  have z := tail_cap p n hs h
  simp only [accepts,Bool.and_eq_true] at h
  rw [budget,Nat.cast_add,Nat.cast_max]
  unfold Arc.row
  apply (plus ((continuous_const.mul (SpectralCap.smooth _).continuous).add
    (continuous_const.mul (SpectralCap.smooth _).continuous))).trans
  refine add_le_add ((plus (continuous_const.mul (SpectralCap.smooth _).continuous)).trans ?_) z
  change rms (fun x => s*realPart (jet p.l n) x) +
    rms (fun x => (1-s)*realPart (jet p.r n) x) ≤ _
  rw [scale,scale,abs_of_nonneg hs.1,abs_of_nonneg (sub_nonneg.mpr hs.2)]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    ((rms_row _ h.1.1).trans (le_max_left _ (charge (jet p.r n):ℝ))) hs.1)
    (mul_le_mul_of_nonneg_left ((rms_row _ h.1.2).trans (le_max_right (charge (jet p.l n):ℝ) _))
      (sub_nonneg.mpr hs.2))).trans_eq ?_
  ring

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass.rms_row
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass.size
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass.tail_cap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass.cap
