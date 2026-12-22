import Migration.Carrier.TraceSpace.TraceGain

/-! # A parametrix small in both integrated and uniform Wiener norms -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TraceSpace

section
open Evolution Wiener Reconstruction Comparison Damped
variable {a b d L ξ t H M K A B D : ℝ} {N m : ℤ} {i j k : ℕ}
variable {p₀ q₁ : ℤ → Paths a b} {f g u v : Wiener.Field a b}
variable {c w z : Wiener.Field a b} {l : a ≤ b}

theorem Integrated.nn (p : Integrated N j L u M) : 0 ≤ M := by
  simpa only [gain_top,one_mul] using (p 4 le_rfl).nn

theorem Integrated.add (p : Integrated N j L u A) (q : Integrated N j L v B)
    (d : Classical 4 u) (e : Classical 4 v) : Integrated N j L (u+v) (A+B) := by
  intro i r
  rw [jet_add d e r,mul_add]
  exact (p i r).add (q i r)

theorem Integrated.enlarge (p : Integrated N j L u A) (h : 0 < L) (d : A ≤ B) : Integrated N j L u B :=
  fun i r => (p i r).enlarge (mul_le_mul_of_nonneg_left d (gain_nn h _))

theorem Integrated.lower (p : Integrated N j L u A) (h : 1 ≤ L) (r : i ≤ 3) :
    Mass N j (jet i u) (L⁻¹*A) :=
  (p i (by omega)).enlarge (mul_le_mul_of_nonneg_right (lower_gain h r) p.nn)

theorem time_term (p : Cap N j (jet k c) K) (q : Mass N j (jet (i-k) u) M) :
    Mass N j (term i k c u) ((i.choose k:ℝ)*(K*M)) := by
  have t := (p.localize q).smul (i.choose k:ℂ)
  simpa only [term,Complex.norm_natCast] using t


variable (h : Multiplier l N j d c w K) (bL : 1 ≤ L) (p : Classical 4 u) (r : Integrated N j L u M)

include h bL p r
theorem time_multiply : Integrated N j L (c*u) (16*K*M) := by
  have k := h.bound.nn
  have s := r.nn
  intro i e
  rw [jet_mul h.regular p e]
  have y (m : ℕ) (z₀ : m ∈ Finset.range (i+1)) :
      Mass N j (term i m c u) ((i.choose m:ℝ)*(K*(gain L i*M))) := by
    have v : m ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp z₀)
    exact time_term (h.space m (v.trans e))
      ((r _ (by omega)).enlarge (mul_le_mul_of_nonneg_right
        (gain_mono bL (Nat.sub_le _ _)) s))
  have z := Wiener.Bound.combine _ y
  rw [← Finset.sum_mul] at z
  have u := gain_nn (zero_lt_one.trans_le bL) i
  exact z.enlarge ((mul_le_mul_of_nonneg_right (binomial_bound e)
    (by positivity)).trans (le_of_eq (by ring)))

theorem time_commutator : Mass N j (commutator c u) (15*K*(L⁻¹*M)) := by
  rw [commutator_eq h.regular p]
  have y (m : ℕ) (d : m ∈ Finset.range 4) :
      Mass N j (term 4 (m+1) c u) ((Nat.choose 4 (m+1):ℝ)*(K*(L⁻¹*M))) :=
    time_term (h.space _ (Finset.mem_range.mp d)) (r.lower bL (by omega))
  have z := Wiener.Bound.combine _ y
  have t : (∑ i ∈ Finset.range 4, (Nat.choose 4 (i+1):ℝ)) = 15 := by
    rw [← Nat.cast_sum]
    norm_num [Finset.sum_range_succ,Nat.choose]
  rw [← Finset.sum_mul,t,← mul_assoc] at z
  exact z

theorem time_charge : Mass N j (charge c w u) (cost K*(L⁻¹*M)) := by
  have a := h.space 0 (by decide)
  have b := r.lower bL (i:=0) (by decide)
  rw [zero_jet] at a b
  have t := (Wiener.Bound.one N j).sub a
  have s := (h.bound.localize b).add (t.localize (time_commutator h bL p r))
  exact s.enlarge (le_of_eq (by unfold cost; ring))

end

/-! ## Trace and integral estimates through one correction -/

section
open Evolution Wiener Reconstruction Comparison Damped
variable {a b d L ξ t H M K A B D : ℝ} {N m : ℤ} {i j k : ℕ}
variable {f g u v : Wiener.Field a b}
variable {c w : Wiener.Field a b} {l : a ≤ b}

open Damped.Stage
variable {P Q : Stage a b} (h : Multiplier l N j d c w K) (bL : 1 ≤ L)

structure Accumulated (d : ℝ) (N : ℤ) (j : ℕ) (L K : ℝ) (k : ℕ) (P : Stage a b) (M : ℝ) : Prop where
  tail : Mass N j P.tail M
  derivatives : Integrated N j L P.value (budget K k*M)
  trace : Cap N j P.value (budget K k*(d*M))
  error : Mass N j P.error (budget K k*(L⁻¹*M))

theorem accumulated_start (L K : ℝ) (p : Mass N j f M) : Accumulated d N j L K 0 (Stage.start f) M := by
  refine ⟨p,?_,?_,?_⟩
  · intro i _
    have z : jet i (0 : Wiener.Field a b) = 0 := by
      funext y
      change iteratedDeriv i (0 : ℝ → ℂ) y.2 = 0
      simp
    simp only [Stage.start,z,budget,zero_mul,mul_zero]
    exact Wiener.Bound.zero _ _ _
  · simp only [Stage.start,budget,zero_mul]
    exact Wiener.Bound.zero _ _ _
  simp only [Stage.start,budget,zero_mul]
  exact Wiener.Bound.zero _ _ _

include h bL
theorem accumulated_step (hd : 0 < d) (t : Cap N j u (d*M)) (o : Classical 4 u) (r : Integrated N j L u M)
    (v : Classical 4 P.value) (p : Accumulated d N j L K k P M) :
    Accumulated d N j L K (k+1) (Stage.step c w u P) M := by
  have a := h.bound.nn
  have b := r.nn
  have i := budget_nn a k
  have e := cost_nn a
  have hl := zero_lt_one.trans_le bL
  refine ⟨p.tail,?_,?_,?_⟩
  · have m := r.add (time_multiply h bL v p.derivatives) o (h.regular.mul v)
    apply m.enlarge hl
    rw [budget]
    nlinarith [mul_nonneg (add_nonneg a e) (mul_nonneg i b)]
  · have y := h.space 0 (by decide)
    rw [zero_jet] at y
    apply (t.add (y.mul p.trace)).enlarge
    rw [budget]
    nlinarith [mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) a) e) i)
      (mul_nonneg hd.le b)]
  have y := h.space 0 (by decide)
  rw [zero_jet] at y
  apply ((y.localize p.error).add (time_charge h bL v p.derivatives)).enlarge
  rw [budget]
  have s : 0 ≤ L⁻¹*M := by positivity
  nlinarith [mul_nonneg (mul_nonneg a i) s]

end

/-! ## Absorbing the error in the time integral without constructing a second inverse -/

section
open Evolution Wiener Reconstruction Comparison Damped
variable {a b d L ξ t H M K A B D : ℝ} {N m : ℤ} {i j k : ℕ}
variable {f g u v : Wiener.Field a b}
variable {c w : Wiener.Field a b} {l : a ≤ b}

open Damped.Stage
variable (h : Multiplier l N j d c w K) (n : 0 < N) (hd : 0 < d) (bL : 1 ≤ L)
  (z : Cap N j (c^k) (1/4)) (s : 4*budget K k ≤ L)

include h n hd bL
theorem trial_mass (p : Mass N j f M) (k : ℕ) :
    Accumulated d N j L K k (trial l N d L c w k f) M := by
  induction k generalizing f with
  | zero => exact accumulated_start L K p
  | succ k ih =>
    obtain ⟨A,t⟩ := finite_cap p
    have a := zero_lt_one.trans_le bL
    have v := trial_equation h n hd bL (fourth_sharp l n hd a t) k
    exact accumulated_step h bL hd (solve_trace l n hd a p) (solve_classical l n hd a t)
      (solve_mass l n hd a p) v.regular (ih (sharp_mass l n hd a p))

theorem trial_integral (p : Mass N j f M) (k : ℕ) (z : Cap N j (c^k) (1/4)) (u : 4*budget K k ≤ L) :
    Mass N j (residualMap l N d L c w k f) (M/2) := by
  have b := trial_mass h n hd bL p k
  refine ((z.localize b.tail).sub b.error).enlarge ?_
  have y : budget K k * L⁻¹ ≤ 1/4 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (zero_lt_one.trans_le bL)]
    linarith
  rw [← mul_assoc]
  linarith [mul_le_mul_of_nonneg_right y p.nn]

include z s
theorem corrected_mass (p : Cap N j u A)
    (e : Mass N j (u-residualMap l N d L c w k u) M) : Mass N j u (2*M) := by
  obtain ⟨w₀,d₀,rfl,_⟩ := p
  let V := Frequency.orderNorm (LongPeriod.weight N) j (incl a b ∘ w₀)
  have t : Mass N j (view N w₀) V := ⟨w₀,d₀,rfl,le_rfl⟩
  have b := e.add (trial_integral h n hd bL t k z s)
  rw [sub_add_cancel] at b
  have v : V ≤ M+V/2 := b.read n d₀
  exact t.enlarge (by linarith)

end

end TraceSpace

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TraceSpace.time_multiply
#print axioms MigrationGeometry.Carrier.TraceSpace.time_commutator
#print axioms MigrationGeometry.Carrier.TraceSpace.time_charge
#print axioms MigrationGeometry.Carrier.TraceSpace.accumulated_step
#print axioms MigrationGeometry.Carrier.TraceSpace.trial_mass
#print axioms MigrationGeometry.Carrier.TraceSpace.trial_integral
#print axioms MigrationGeometry.Carrier.TraceSpace.corrected_mass
