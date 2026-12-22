import Migration.Carrier.TraceSpace.GradedEmbeddingLaw

/-! # Stability of slope reciprocals in the zero-order graded expansion -/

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

theorem Graded.series {F : ι → Wiener.Field a b} {U : ι → ℝ} (s : Summable U)
    (h : ∀ t, Graded N L R 0 (F t) (U t)) :
    Graded N L R 0 (fun z => ∑' t, F t z) (∑' t, U t) := by
  unfold Graded at h
  choose I m w x c p using h
  let C (d : Σ t, I t) := c d.1 d.2
  have l : Summable (fun t => ∑' i, c t i) := s.of_nonneg_of_le
    (fun t => tsum_nonneg (fun i => ((p t).1 i).cost)) (fun t => (p t).2.2.1)
  have v : Summable C := (summable_sigma_of_nonneg (f:=C)
    (fun d => ((p d.1).1 d.2).cost)).mpr ⟨fun t => (p t).2.1,l⟩
  refine ⟨Σ t, I t,fun d => m d.1 d.2,fun d => w d.1 d.2,fun d => x d.1 d.2,C,
    fun d => (p d.1).1 d.2,v,?_,?_⟩
  · have e := v.hasSum.sigma (g:=fun t => ∑' i, c t i) (fun t => (p t).2.1.hasSum)
    exact hasSum_le (fun t => (p t).2.2.1) e s.hasSum
  intro z
  let y (d : Σ t, I t) := carrier N (m d.1 d.2) (x d.1 d.2) z
  have u : Summable y := Summable.of_norm_bounded v (fun d => by
    simp only [y,carrier,norm_mul,tone_norm,mul_one]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans (((p d.1).1 d.2).trace rfl))
  have e := u.hasSum.sigma (g:=fun t => F t z) (fun t => (p t).2.2.2 z)
  change HasSum y (∑' t, F t z)
  rw [e.tsum_eq]
  exact u.hasSum

end

/-! ## Summable reciprocal tails under a small zeroth-order hypothesis -/

section
open Evolution Frequency LongPeriod CellFourier Wiener
variable {a b H M K A B D R L w z : ℝ} {N m n : ℤ} {i j k : ℕ}
variable {x y : Paths a b} {f g u v : Wiener.Field a b}
variable {ι κ : Type}

theorem Graded.powers (r : 0 ≤ R) (p : Graded N L R 0 f A) (s : 16*A ≤ 1/2) (n : ℕ) :
    Graded N L R 0 (f^(n+1)) ((1/2)^n*A) := by
  induction n with
  | zero => simpa using p
  | succ n h =>
    rw [pow_succ f]
    have k : 0 ≤ (1/2:ℝ)^n*A := mul_nonneg (by positivity) p.nn
    apply (h.product r p).enlarge
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right s k]

theorem scalar_tail (x : ℂ) (h : ‖x‖ < 1) :
    ∑' n : ℕ, x^(n+1) = (1-x)⁻¹-1 := by
  have t := (hasSum_nat_add_iff' (f:=fun n : ℕ => x^n) (g:=(1-x)⁻¹) 1).mpr
    (hasSum_geometric_of_norm_lt_one (ξ:=x) h)
  simpa using t.tsum_eq

theorem Graded.geometric (r : 0 ≤ R) (p : Graded N L R 0 f A) (s : 16*A ≤ 1/2) :
    Graded N L R 0 ((1-f)⁻¹-1) (2*A) ∧ (1-f)*(1-f)⁻¹ = 1 := by
  have h (y : Cylinder a b) : ‖f y‖ < 1 := by linarith [p.trace.point y]
  have u := Graded.series (F:=fun n => f^(n+1)) (summable_geometric_two.mul_right A)
    (p.powers r s)
  have e : (fun y => ∑' n : ℕ, (f^(n+1)) y) = (1-f)⁻¹-1 := by
    funext y
    simp only [Pi.pow_apply,Pi.sub_apply,Pi.inv_apply,Pi.one_apply]
    exact scalar_tail _ (h y)
  rw [e,(hasSum_geometric_two.mul_right A).tsum_eq] at u
  refine ⟨u,?_⟩
  funext y
  change (1-f y)*(1-f y)⁻¹ = 1
  apply mul_inv_cancel₀
  intro z
  have a := h y
  rw [← sub_eq_zero.mp z,norm_one] at a
  exact (lt_irrefl _ a)

end

/-! ## Perturbed divisors with no dependence on the ratio of time norms -/

section
open Evolution Frequency LongPeriod CellFourier Wiener
variable {a b H M K A B D R L w z : ℝ} {N m n : ℤ} {i j k : ℕ}
variable {x y : Paths a b} {f g u v : Wiener.Field a b}
variable {ι κ : Type}

theorem Graded.perturb (r : 0 ≤ R) (h : Cap N 4 f⁻¹ K) (eq : f*f⁻¹ = 1)
    (p : Graded N L R 0 (g-f) A) (s : 16*(A*K) ≤ 1/2) :
    Graded N L R 0 (g⁻¹-f⁻¹) (2*(A*K)*K) ∧ g*g⁻¹ = 1 := by
  have v : Graded N L R 0 (1-g*f⁻¹) (A*K) := by
    rw [show 1-g*f⁻¹ = -((g-f)*f⁻¹) by rw [sub_mul,eq,neg_sub]]
    exact (p.smooth r h).neg
  obtain ⟨b,e⟩ := v.geometric r s
  rw [sub_sub_cancel] at b e
  have c : g*((g*f⁻¹)⁻¹*f⁻¹) = 1 := by rw [← e]; ring
  have t : (g*f⁻¹)⁻¹*f⁻¹ = g⁻¹ := by
    funext y
    exact (inv_eq_of_mul_eq_one_right (congrFun c y)).symm
  have u := b.smooth r h
  rw [sub_mul,one_mul,t] at u
  rw [t] at c
  exact ⟨u,c⟩

theorem Graded.mixed (r : 0 ≤ R) (p : Graded N L R i f A)
    (h : Cap N 4 u B) (q : Graded N L R 0 (g-u) K) :
    Graded N L R i (f*g) (A*(B+16*K)) := by
  have d := (p.smooth r h).add (p.product r q)
  rw [← mul_add,add_sub_cancel] at d
  exact d.enlarge (le_of_eq (by ring))

theorem Graded.divisor_change {W : Wiener.Field a b} (r : 0 ≤ R) (h : Cap N 4 u⁻¹ B)
    (p : Graded N L R 0 (f⁻¹-u⁻¹) K) (q : Graded N L R 0 (g⁻¹-u⁻¹) K)
    (ef : f*f⁻¹ = 1) (eg : g*g⁻¹ = 1) (d : Graded N L R 0 (W*(f-g)) A) :
    Graded N L R 0 (W*(f⁻¹-g⁻¹)) (A*(B+16*K)*(B+16*K)) := by
  have w : W*(f⁻¹-g⁻¹) = -(W*(f-g)*f⁻¹*g⁻¹) := by
    calc
      _ = W*(f⁻¹*(g*g⁻¹)-g⁻¹*(f*f⁻¹)) := by rw [ef,eg,mul_one,mul_one]
      _ = _ := by ring
  rw [w]
  exact ((d.mixed r h p).mixed r h q).neg

end

end TraceSpace

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TraceSpace.Graded.series
#print axioms MigrationGeometry.Carrier.TraceSpace.Graded.geometric
#print axioms MigrationGeometry.Carrier.TraceSpace.Graded.perturb
#print axioms MigrationGeometry.Carrier.TraceSpace.Graded.divisor_change
