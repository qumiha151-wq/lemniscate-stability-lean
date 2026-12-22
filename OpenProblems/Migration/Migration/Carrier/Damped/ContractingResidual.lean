import Migration.Carrier.Damped.ParametrixStep

/-! # A uniformly contracting remainder and exact inversion of the forcing -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Damped

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {f g u v : Wiener.Field a b}

variable {c w z : Wiener.Field a b} {l : a ≤ b}
  {A B D : ℝ}



open Stage

variable (h : Multiplier l N j d c w K) (n : 0 < N) (hd : 0 < d) (bL : 1 ≤ L)
  (p : Cap N j f M) (q : Cap N j g H)

def trial (l : a ≤ b) (N : ℤ) (d L : ℝ) (c w : Wiener.Field a b) :
    ℕ → Wiener.Field a b → Stage a b
  | 0, f => Stage.start f
  | k+1, f =>
    let u := solve l N d L f
    Stage.step c w u (trial l N d L c w k (jet 4 u))

def residualMap (l : a ≤ b) (N : ℤ) (d L : ℝ) (c w : Wiener.Field a b)
    (k : ℕ) (f : Wiener.Field a b) :=
  let P := trial l N d L c w k f
  c^k*P.tail-P.error

include h n hd bL p

theorem trial_spec (k : ℕ) :
    let P := trial l N d L c w k f
    law l d L c k f P ∧ Good N j L K k P M := by
  induction k generalizing f with
  | zero => exact ⟨law_start l d L c f,good_start L K p⟩
  | succ k ih =>
    have s := zero_lt_one.trans_le bL
    have m := solve_exact l n hd s p
    obtain ⟨a,b⟩ := ih (fourth_sharp l n hd s p)
    exact ⟨law_step h m a,good_step h bL m.regular
      (fun _ u => solve_gain l n hd s p u) (Solves.regular a) b⟩

theorem trial_equation (k : ℕ) :
    Solves l d L (1-c) (f-residualMap l N d L c w k f) (trial l N d L c w k f).value := by
  unfold residualMap
  rw [sub_sub_eq_add_sub,add_sub_right_comm]
  exact (trial_spec h n hd bL p k).1

theorem trial_estimate (k : ℕ) (z : Cap N j (c^k) (1/4)) (u : 4*budget K k ≤ L) :
    Cap N j (residualMap l N d L c w k f) (M/2) := by
  have b := (trial_spec h n hd bL p k).2
  refine ((z.mul b.tail).sub b.error).enlarge ?_
  have y : budget K k * L⁻¹ ≤ 1/4 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (zero_lt_one.trans_le bL)]
    linarith
  rw [← mul_assoc]
  linarith [mul_le_mul_of_nonneg_right y p.nn]

end

/-! ## The actual residual contracts on differences, independently of the radius -/

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {f g u v : Wiener.Field a b}

variable {c w : Wiener.Field a b} {l : a ≤ b}
  {A B D : ℝ}



open Stage

variable (h : Multiplier l N j d c w K) (n : 0 < N) (hd : 0 < d) (bL : 1 ≤ L)
  (p : Cap N j f M) (q : Cap N j g H)


variable (z : Cap N j (c^k) (1/4)) (s : 4*budget K k ≤ L)

include h n hd bL p q
theorem trial_sub (k : ℕ) :
    let P := trial l N d L c w k f
    let Q := trial l N d L c w k g
    trial l N d L c w k (f-g) =
      ⟨P.value-Q.value,P.tail-Q.tail,P.error-Q.error⟩ := by
  induction k generalizing f g with
  | zero =>
    simp only [trial,Stage.start,sub_zero]
  | succ k ih =>
    have a := zero_lt_one.trans_le bL
    have t := fourth_sharp l n hd a p
    have v := fourth_sharp l n hd a q
    have x := (trial_spec h n hd bL t k).1
    have y := (trial_spec h n hd bL v k).1
    simp only [trial,solve_sub l n hd a p q,
      jet_sub (solve_classical l n hd a p) (solve_classical l n hd a q) le_rfl,ih t v,
      Stage.step,charge_sub h.regular (Solves.regular x) (Solves.regular y),mul_sub]
    congr 1 <;> abel

theorem residual_sub (k : ℕ) :
    residualMap l N d L c w k (f-g) =
      residualMap l N d L c w k f - residualMap l N d L c w k g := by
  simp only [residualMap,trial_sub h n hd bL p q k,mul_sub]
  abel

include z s
theorem residual_contracts (u : Cap N j (f-g) D) :
    Cap N j (residualMap l N d L c w k f - residualMap l N d L c w k g) (D/2) := by
  rw [← residual_sub h n hd bL p q k]
  exact trial_estimate h n hd bL u k z s

end

/-! ## Exact inversion of the residual and its Lipschitz estimate -/

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {f g u v : Wiener.Field a b}

variable {c w : Wiener.Field a b} {l : a ≤ b}
  {A B D : ℝ}



open Stage

variable (h : Multiplier l N j d c w K) (n : 0 < N) (hd : 0 < d) (bL : 1 ≤ L)
  (p : Cap N j f M) (q : Cap N j g H)


variable (z : Cap N j (c^k) (1/4)) (s : 4*budget K k ≤ L)

theorem cap_absorb (n : 0 < N) (p : Cap N j f M) (q : Cap N j g H)
    (t : ∀ {D}, Cap N j g D → Cap N j (g-f) (D/2)) : Cap N j g (2*M) := by
  obtain ⟨w,d,rfl,_⟩ := q
  have b : Cap N j (view N w) (orderNorm (LongPeriod.weight N) j w) := ⟨w,d,rfl,le_rfl⟩
  have e := (t b).add p
  rw [sub_add_cancel] at e
  have r : orderNorm (LongPeriod.weight N) j w ≤ orderNorm (LongPeriod.weight N) j w / 2 + M :=
    e.read n d
  exact b.enlarge (by linarith)

include h n hd bL z s
theorem exact_forcing (p : Cap N j f M) :
    ∃ u, Cap N j u (2*M) ∧ u-residualMap l N d L c w k u = f := by
  let T (u : Wiener.Field a b) := f+residualMap l N d L c w k u
  have g : Contracts N j T (2*M) := by
    intro u v D x y t
    simp only [T,add_sub_add_left_eq_sub]
    exact residual_contracts h n hd bL x y z s t
  have a : T 0 = f := by
    have o := residual_sub h n hd bL p p k
    rw [sub_self,sub_self] at o
    simp only [T,o,add_zero]
  obtain ⟨u,e,t⟩ := g.solve n (by rw [a,mul_div_cancel_left₀ _ (by norm_num)]; exact p)
  exact ⟨u,e,sub_eq_iff_eq_add.mpr t.symm⟩

theorem forcing_difference (p : Cap N j u M) (q : Cap N j v H)
    (d₀ : Cap N j ((u-residualMap l N d L c w k u)-(v-residualMap l N d L c w k v)) D) :
    Cap N j (u-v) (2*D) := by
  apply cap_absorb n d₀ (p.sub q)
  intro A a
  rw [show u-v-((u-residualMap l N d L c w k u)-(v-residualMap l N d L c w k v)) =
    residualMap l N d L c w k u-residualMap l N d L c w k v by abel]
  exact residual_contracts h n hd bL p q z s a

end

end Damped

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Damped.trial_equation
#print axioms MigrationGeometry.Carrier.Damped.trial_estimate
#print axioms MigrationGeometry.Carrier.Damped.trial_sub
#print axioms MigrationGeometry.Carrier.Damped.residual_contracts
#print axioms MigrationGeometry.Carrier.Damped.exact_forcing
#print axioms MigrationGeometry.Carrier.Damped.forcing_difference
