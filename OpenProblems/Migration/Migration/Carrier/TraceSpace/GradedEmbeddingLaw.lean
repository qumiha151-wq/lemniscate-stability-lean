import Migration.Carrier.TraceSpace.GradedProducts

/-! # Return from graded expansions to both original physical Fourier norms -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TraceSpace

section
open Evolution Frequency LongPeriod CellFourier Wiener
variable {a b H M K A B D R L w z : ℝ} {N m n : ℤ} {i j k : ℕ}
variable {x y : Paths a b} {f g u v : Wiener.Field a b}
variable {ι κ : Type}

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
  {m₀ : ι → ℤ} {v₀ : ι → E} {p : ι → Paths a b} {c : ι → ℝ}

def collect (m₀ : ι → ℤ) (v₀ : ι → E) (n : ℤ) := ∑' t : m₀ ⁻¹' {n}, v₀ t

theorem collect_order (s : Summable c)
    (h : ∀ t, LongPeriod.weight N (m₀ t)^i*‖v₀ t‖ ≤ c t) :
    Summable v₀ ∧ OrderSum (LongPeriod.weight N) i (collect m₀ v₀) ∧
    orderNorm (LongPeriod.weight N) i (collect m₀ v₀) ≤ ∑' t, c t := by
  have u : Summable v₀ := Summable.of_norm_bounded s (fun t =>
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (weight_one N (m₀ t)))).trans (h t))
  have g := s.hasSum.tsum_fiberwise m₀
  have d (n : ℤ) : LongPeriod.weight N n^i * ‖collect m₀ v₀ n‖ ≤
      ∑' t : m₀ ⁻¹' {n}, c t := by
    have l : 0 < LongPeriod.weight N n^i := pow_pos (zero_lt_one.trans_le (weight_one N n)) _
    rw [mul_comm,← le_div_iff₀ l]
    apply (u.subtype (m₀ ⁻¹' {n})).hasSum.norm_le_of_bounded
      ((s.subtype (m₀ ⁻¹' {n})).hasSum.div_const _)
    intro t
    change ‖v₀ t‖ ≤ c t / _
    rw [le_div_iff₀ l,mul_comm]
    have v := h t
    rwa [show m₀ t = n from t.property] at v
  have a : OrderSum (LongPeriod.weight N) i (collect m₀ v₀) :=
    g.summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg ((long_weight N).nn _) _)
      (norm_nonneg _)) d
  exact ⟨u,a,hasSum_le d a.hasSum g⟩

theorem collect_view (s : Summable p)
    (h : ∀ y, HasSum (fun t => carrier N (m₀ t) (p t) y) (f y)) :
    view N (collect m₀ p) = f := by
  funext y
  apply HasSum.tsum_eq
  apply ((h y).tsum_fiberwise m₀).congr_fun
  intro n
  have u := (ContinuousMap.evalCLM ℂ y.1).hasSum (s.subtype (m₀ ⁻¹' {n})).hasSum
  symm
  apply HasSum.tsum_eq
  apply (u.mul_right (tone (waveNo N n) y.2)).congr_fun
  intro t
  rw [carrier,show m₀ t = n from t.property]
  rfl

theorem collect_incl (s : Summable p) :
    incl a b ∘ collect m₀ p = collect m₀ (incl a b ∘ p) := by
  funext n
  exact (incl a b).map_tsum (s.subtype (m₀ ⁻¹' {n}))

end

/-! ## The critical and trace embeddings of graded expansions -/

section
open Evolution Frequency LongPeriod CellFourier Wiener
variable {a b H M K A B D R L w z : ℝ} {N m n : ℤ} {i j k : ℕ}
variable {x y : Paths a b} {f g u v : Wiener.Field a b}
variable {ι κ : Type}

theorem Graded.trace (q : Graded N L R 0 f A) : Cap N 0 f A := by
  obtain ⟨I,m,w,x,c,h,s,e,v⟩ := q
  have u (t : I) : LongPeriod.weight N (m t)^0 * ‖x t‖ ≤ c t := by
    rw [pow_zero,one_mul]
    exact (h t).trace rfl
  obtain ⟨d,y,z⟩ := collect_order s u
  exact ⟨_,y,collect_view d v,z.trans e⟩

theorem Graded.joint (q : Graded N L R i f A) (r : 0 ≤ R) (k : i ≤ 3) :
    Joint N 1 R f A := by
  obtain ⟨I,m,w,x,c,h,s,e,v⟩ := q
  have u (t : I) : LongPeriod.weight N (m t)^1 * ‖x t‖ ≤ R*c t := by
    rw [pow_one]
    exact ((h t).weighted k).1
  have l (t : I) : LongPeriod.weight N (m t)^1 * ‖(incl a b ∘ x) t‖ ≤ c t := by
    rw [pow_one]
    exact ((h t).weighted k).2
  obtain ⟨d,y,z⟩ := collect_order (s.mul_left R) u
  rw [tsum_mul_left] at z
  have p := collect_view d v
  refine ⟨⟨_,y,p,z.trans (mul_le_mul_of_nonneg_left e r)⟩,_,y,p,?_⟩
  change orderNorm (LongPeriod.weight N) 1 (incl a b ∘ collect m x) ≤ A
  rw [collect_incl d]
  exact (collect_order s l).2.2.trans e

theorem Graded.subcritical (q : Graded N L R i f A) (r : 0 ≤ R) (l : 0 < L) (k : i ≤ 2) :
    Joint N 1 R f (L⁻¹*A) :=
  (q.raise r l).joint r (by omega)

end

end TraceSpace

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TraceSpace.collect_order
#print axioms MigrationGeometry.Carrier.TraceSpace.collect_view
#print axioms MigrationGeometry.Carrier.TraceSpace.Graded.trace
#print axioms MigrationGeometry.Carrier.TraceSpace.Graded.joint
#print axioms MigrationGeometry.Carrier.TraceSpace.Graded.subcritical
