import Migration.Carrier.CellFourier.DefectSeries

/-! # Long-period Wiener products with a common action on both time norms -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace CellFourier

section

open Frequency Evolution LongPeriod
variable {a b : ℝ} {N : ℤ} {j : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (T : Times S)
  {p q : ℤ → Paths a b} {u v : ℤ → E} {C L : ℝ}
  {f g : ℝ → ℝ → ℂ}

def times (p : ℤ → Paths a b) (u : ℤ → E) := conv (fun m => ⇑(T.op (p m))) u

variable [CompleteSpace E]

theorem times_bound (r : OrderSum (weight N) j p) (s : OrderSum (weight N) j u) :
    (∀ i, HasSum (fun m => T.op (p m) (u (i-m))) (times T p u i)) ∧
    OrderSum (weight N) j (times T p u) ∧
    orderNorm (weight N) j (times T p u) ≤ orderNorm (weight N) j p * orderNorm (weight N) j u :=
  (long_weight N).conv (fun _ => norm_nonneg _) r (T:=fun m => ⇑(T.op (p m)))
    (fun m => T.bound (p m)) s

theorem times_linear (r : OrderSum (weight N) j p) (s : OrderSum (weight N) j u)
    (t : OrderSum (weight N) j v) (z : ℂ) :
    times T p (z • u + v) = z • times T p u + times T p v := by
  funext i
  apply HasSum.tsum_eq
  apply ((((times_bound T r s).1 i).const_smul z).add ((times_bound T r t).1 i)).congr_fun
  intro m
  simp only [Pi.add_apply,Pi.smul_apply,map_add,map_smul]

omit [CompleteSpace E] in
theorem times_map (r : OrderSum (weight N) j p) (s : OrderSum (weight N) j q) :
    S.out ∘ times (supTimes a b) p q = times T p (S.out ∘ q) := by
  funext i
  symm
  apply HasSum.tsum_eq
  apply (S.out.hasSum ((times_bound (supTimes a b) r s).1 i)).congr_fun
  exact fun _ => T.out _ _

theorem Expansion.times_le (h : Expansion N j p f C) (s : OrderSum (weight N) j u)
    (l : orderNorm (weight N) j u ≤ L) :
    OrderSum (weight N) j (times T p u) ∧ orderNorm (weight N) j (times T p u) ≤ C * L := by
  obtain ⟨_,w,t⟩ := times_bound T h.sum s
  exact ⟨w,t.trans (mul_le_mul h.bound l (norm_nn (long_weight N).nn _ _)
    ((norm_nn (long_weight N).nn _ _).trans h.bound))⟩

end

/-! ## The coefficient product represents ordinary multiplication in physical variables -/

section

open Frequency Evolution LongPeriod
variable {a b : ℝ} {N : ℤ} {j : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (T : Times S)
  {p q : ℤ → Paths a b} {u v : ℤ → E} {C L : ℝ}
  {f g : ℝ → ℝ → ℂ}

def split : ℤ × ℤ ≃ ℤ × ℤ where
  toFun x := (x.2,x.1-x.2)
  invFun x := (x.1+x.2,x.1)
  left_inv := by rintro ⟨i,k⟩; simp
  right_inv := by rintro ⟨i,k⟩; simp

theorem absolute_terms (s : OrderSum (weight N) j p) (t : Icc a b) (x : ℝ) :
    Summable (fun n => ‖p n t * tone (waveNo N n) x‖) := by
  have w : Summable fun n => ‖p n‖ := by
    simpa only [OrderSum,pow_zero,one_mul] using (order_lower (weight_one N) (Nat.zero_le _) s).1
  refine w.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  rw [norm_mul,tone_norm,mul_one]
  exact ContinuousMap.norm_coe_le_norm _ _

theorem product_value (r : OrderSum (weight N) j p) (s : OrderSum (weight N) j q)
    (v : Represents N p f) (w : Represents N q g) :
    Represents N (times (supTimes a b) p q) (fun t x => f t x * g t x) := by
  intro t x
  have h := ((absolute_terms r t x).mul_of_nonneg (absolute_terms s t x)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
  have y := (v t x).mul (w t x) (Summable.of_norm_bounded h (fun _ => norm_mul_le ..))
  apply (split.hasSum_iff.mpr y).prod_fiberwise
  intro i
  have z := (ContinuousMap.evalCLM ℂ t).hasSum ((times_bound (supTimes a b) r s).1 i)
  apply (z.mul_right (tone (waveNo N i) x)).congr_fun
  intro m
  change p m t * tone (waveNo N m) x * (q (i-m) t * tone (waveNo N (i-m)) x) =
    p m t * q (i-m) t * tone (waveNo N i) x
  have e : waveNo N i = waveNo N m + waveNo N (i-m) := by
    rw [← waveNo_add,add_sub_cancel]
  rw [e,tone_add]
  ring

theorem Expansion.product (r : Expansion N j p f C) (s : Expansion N j q g L) :
    Expansion N j (times (supTimes a b) p q) (fun t x => f t x * g t x) (C*L) :=
  let h := r.times_le (supTimes a b) s.sum s.bound
  ⟨h.1,h.2,product_value r.sum s.sum r.value s.value⟩

end

/-! ## Sums of products keep the weighted norm and the physical value -/

section

open Frequency Evolution LongPeriod
variable {a b : ℝ} {N : ℤ} {j : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (T : Times S)
  {p q : ℤ → Paths a b} {u v : ℤ → E} {C L : ℝ}
  {f g : ℝ → ℝ → ℂ}

variable {ι : Type*} [Fintype ι]

theorem Represents.sum {z : ι → ℤ → Paths a b} {F : ι → ℝ → ℝ → ℂ}
    (r : ∀ i, Represents N (z i) (F i)) :
    Represents N (∑ i, z i) (fun t x => ∑ i, F i t x) := by
  intro τ x
  apply (hasSum_sum (s:=Finset.univ) (fun i _ => r i τ x)).congr_fun
  intro n
  rw [Finset.sum_apply,ContinuousMap.sum_apply,Finset.sum_mul]

theorem Represents.add (r : Represents N p f) (s : Represents N q g) :
    Represents N (p+q) (fun t x => f t x + g t x) := by
  intro τ x
  apply ((r τ x).add (s τ x)).congr_fun
  intro n
  rw [Pi.add_apply,ContinuousMap.add_apply,add_mul]

theorem Represents.smul (r : Represents N p f) (z : ℂ) :
    Represents N (z • p) (fun t x => z * f t x) := by
  intro τ x
  apply ((r τ x).mul_left _).congr_fun
  intro n
  rw [Pi.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc]

theorem Expansion.sum_all {z : ι → ℤ → Paths a b} {F : ι → ℝ → ℝ → ℂ} {M : ι → ℝ}
    (r : ∀ i, Expansion N j (z i) (F i) (M i)) :
    Expansion N j (∑ i, z i) (fun t x => ∑ i, F i t x) (∑ i, M i) :=
  let q := order_finite_le (long_weight N).nn (fun i => (r i).sum) (fun i => (r i).bound)
  ⟨q.1,q.2,Represents.sum (fun i => (r i).value)⟩

theorem Expansion.add (r : Expansion N j p f C) (s : Expansion N j q g L) :
    Expansion N j (p+q) (fun t x => f t x + g t x) (C+L) :=
  let h := Center.order_add (long_weight N) r.sum s.sum
  ⟨h.1,h.2.trans (add_le_add r.bound s.bound),r.value.add s.value⟩

end

end CellFourier

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.CellFourier.times_linear
#print axioms MigrationGeometry.Carrier.CellFourier.times_map
#print axioms MigrationGeometry.Carrier.CellFourier.Expansion.times_le
#print axioms MigrationGeometry.Carrier.CellFourier.product_value
#print axioms MigrationGeometry.Carrier.CellFourier.Expansion.product
#print axioms MigrationGeometry.Carrier.CellFourier.Expansion.sum_all
#print axioms MigrationGeometry.Carrier.CellFourier.Expansion.add
