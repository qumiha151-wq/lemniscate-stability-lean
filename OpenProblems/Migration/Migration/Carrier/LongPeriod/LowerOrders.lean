import Migration.Carrier.LongPeriod.LineBound

/-! # Drop any extra slow or fast moments before restricting to the long circle -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
  {E : Type*} [NormedAddCommGroup E] {x : ℤ → ℤ → E}
variable {t d : ℕ}

theorem lower_fast (s : Mixed wt k wt j x) (v : t ≤ j) :
    Mixed wt k wt t x ∧ mixedNorm wt k wt t x ≤ mixedNorm wt k wt j x := by
  have b := s.bound (w := wt) (y := x) (m := t) (C := 1)
    (fun i => (wt_pos i).le) (fun i => (wt_pos i).le)
    (fun _ e => ⟨(order_lower wt_one v e).1,by rw [one_mul]; exact (order_lower wt_one v e).2⟩)
  rwa [one_mul] at b

theorem lower_orders (s : Mixed wt k wt j x) (u : d ≤ k) (v : t ≤ j) :
    Mixed wt d wt t x ∧ mixedNorm wt d wt t x ≤ mixedNorm wt k wt j x := by
  obtain ⟨a,l⟩ := lower_fast s v
  obtain ⟨b,f⟩ := lower_fast (a.flip wt_pos wt_pos) u
  rw [← b.flip_norm wt_pos wt_pos,a.flip_norm wt_pos wt_pos] at f
  exact ⟨b.flip wt_pos wt_pos,f.trans l⟩

theorem line_estimate (p : 0 < N) (a : |waveNo N r| ≤ 1)
    (s : Mixed wt k wt j x) (u : t ≤ k) (v : t ≤ j) :
    OrderSum (weight N) t (fold N r x) ∧
    orderNorm (weight N) t (fold N r x) ≤ 2^t * mixedNorm wt k wt j x := by
  obtain ⟨b,l⟩ := lower_orders s u v
  obtain ⟨h,e⟩ := fold_bound p a b
  exact ⟨h,e.trans (mul_le_mul_of_nonneg_left l (by positivity))⟩

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.line_estimate
#print axioms MigrationGeometry.Carrier.LongPeriod.lower_orders
