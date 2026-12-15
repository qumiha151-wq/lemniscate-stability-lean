import Migration.SpectralCapArc

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed ExactInitial.Packed.Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

theorem abs_weight (j : ℕ) {u : ℝ} (h : |u| ≤ 1) :
    |pathWeight j u| ≤ 2 := by
  have t : |pathCheb (j+2) u| ≤ 1 := by
    simpa only [Real.cos_arccos (abs_le.mp h).1 (abs_le.mp h).2] using
      (show |pathCheb (j+2) (Real.cos (Real.arccos u))| ≤ 1 by
        rw [pathCheb_cos]; exact Real.abs_cos_le_one _)
  have v : |if j%2=0 then (1:ℝ) else u| ≤ 1 := by split <;> simp [h]
  exact (abs_sub ..).trans ((add_le_add t v).trans_eq (by norm_num))

namespace Arc
variable (p : Arc)
def costTail (n : ℕ) :=
  ∑ j : Fin p.tail.length, 8*(jet (p.tail.get j) n).mass

def budget (a b : Factor) (n : ℕ) :=
  max (a.cost (jet p.l n)) (b.cost (jet p.r n)) + p.costTail n

def accepts (a b : Factor) (n : ℕ) :=
  a.accepts (jet p.l n) && b.accepts (jet p.r n)

theorem tail_bound {s : ℝ} (hs : s ∈ Icc 0 1) (n : ℕ) (x : ℝ) :
    |∑ j : Fin p.tail.length, p.weight s j * realPart (jet (p.tail.get j) n) x| ≤
    (p.costTail n:ℝ) := by
  rw [costTail,Nat.cast_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro j _
  rw [weight,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),Nat.cast_mul,Nat.cast_ofNat]
  have c := abs_weight j.val (show |1-2*s|≤1 from abs_le.mpr
    ⟨by linarith only [hs.2],by linarith only [hs.1]⟩)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 2))
    (absolute _ x) (abs_nonneg _) (by norm_num)).trans_eq ?_
  ring

theorem estimate {a b : Factor} {n : ℕ} {s : ℝ} (o : p.odd)
    (h : p.accepts a b n = true) (hs : s ∈ Icc 0 1) (x : ℝ) :
    |p.row n s x| ≤ (p.budget a b n:ℝ) := by
  obtain ⟨a₀,b₀⟩ := Bool.and_eq_true_iff.mp h
  have l := a.bound (jet p.l n) ((jet_odd _ n).trans o.1) a₀ x
  have r := b.bound (jet p.r n) ((jet_odd _ n).trans o.2.1) b₀ x
  rw [row,budget,Nat.cast_add,Nat.cast_max]
  apply (abs_add_le ..).trans
  refine add_le_add ((abs_add_le ..).trans ?_) (p.tail_bound hs n x)
  rw [abs_mul,abs_mul,abs_of_nonneg hs.1,abs_of_nonneg (sub_nonneg.mpr hs.2)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (l.trans (le_max_left _ (b.cost (jet p.r n):ℝ))) hs.1)
    (mul_le_mul_of_nonneg_left (r.trans (le_max_right (a.cost (jet p.l n):ℝ) _)) (sub_nonneg.mpr hs.2))).trans_eq ?_
  ring

end Arc

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.abs_weight
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.Arc.tail_bound
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.SpectralCap.Arc.estimate
