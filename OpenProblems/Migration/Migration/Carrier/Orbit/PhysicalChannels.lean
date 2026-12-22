import Migration.Carrier.Orbit.ColumnBounds

/-! # Absolute, integrated and peak estimates of the physical columns -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Orbit

section

open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b : ℝ} {N : ℤ} {j r : ℕ} {p q : ℤ → Paths a b}
  {C L J M δ η : ℝ}

variable {f g : Field a b} {P Q : Pair a b} {ρ : ℝ} (n : 0 < N)

open Classical in
def coeff (N : ℤ) (j : ℕ) (f : Field a b) : ℤ → Paths a b :=
  if s : ∃ p : ℤ → Paths a b, OrderSum (weight N) j p ∧ view N p = f then s.choose else 0

theorem coeff_sum (N : ℤ) (j : ℕ) (f : Field a b) :
    OrderSum (weight N) j (coeff N j f) := by
  unfold coeff
  split
  next h => exact h.choose_spec.1
  simp [OrderSum]

theorem coeff_view (h : Cap N j f C) : view N (coeff N j f) = f := by
  obtain ⟨p,s,w,_⟩ := h
  have r : ∃ p : ℤ → Paths a b, OrderSum (weight N) j p ∧ view N p = f := ⟨p,s,w⟩
  rw [coeff,dif_pos r]
  exact r.choose_spec.2

theorem recover_coeff (n : 0 < N) (h : Cap N j f C) :
    orderNorm (weight N) j (coeff N j f) ≤ C :=
  Bound.read (S:=supScale a b) (show Cap N j (view N (coeff N j f)) C by rwa [coeff_view h])
    n (coeff_sum ..)

include n

theorem mass_coeff (h : Cap N j f C) (r : Mass N j f L) :
    orderNorm (weight N) j (incl a b ∘ coeff N j f) ≤ L :=
  Bound.read (S:=massScale a b) (show Mass N j (view N (coeff N j f)) L by rwa [coeff_view h])
    n (coeff_sum ..)

theorem coeff_sub (h : Cap N j f C) (r : Cap N j g L) :
    coeff N j (f-g) = coeff N j f - coeff N j g := by
  have u := coeff_sum N j f
  have w := coeff_sum N j g
  apply unique n (coeff_sum ..) (Evolution.order_sub (long_weight N).nn u w).1
  rw [view_sub u w,coeff_view h,coeff_view r,coeff_view (h.sub r)]

theorem coeff_zero (j : ℕ) :
    coeff N j (0 : Field a b) = 0 := by
  have t := coeff_sub n (Bound.zero N j (supScale a b)) (Bound.zero N j (supScale a b))
  rwa [sub_self,sub_self] at t

end

/-! ## Realization of each column using the same inverse in both norms -/

section

open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b : ℝ} {N : ℤ} {j r : ℕ} {p q : ℤ → Paths a b}
  {C L J M δ η : ℝ}

variable {f g : Field a b} {P Q : Pair a b} {ρ : ℝ} (n : 0 < N)

open Reconstruction Assembly TwoModes
variable {Y : ℝ → ℝ → ℂ} {A B : ℝ} {D : Background Y A B}
  (S : Solver D N a b j C L J) (i : Column)

def out (S : Solver D N a b j C L J) (i : Column) (u : ℤ → Paths a b) :=
  raw N (S.right.sup.y u) (S.right.sup.z u) (S.right.sup.U u) (S.right.sup.u u) i

def channel (S : Solver D N a b j C L J) (i : Column) (f : Field a b) : Field a b :=
  view N (out S i (coeff N j f))

theorem out_sup (s : OrderSum (weight N) j p) :
    Bounded N j (out S i p) (factor N i * (cost C L * orderNorm (weight N) j p)) := by
  obtain ⟨u,v,_⟩ := S.right.proof.sup s
  rw [← cost_scale]
  exact raw_bound S.positive S.pos S.half u v i

theorem out_mass (s : OrderSum (weight N) j p) :
    Bounded N j (incl a b ∘ out S i p)
      (factor N i * (cost C L * orderNorm (weight N) j (incl a b ∘ p))) := by
  have t := (order_map (long_weight N).nn (incl a b) s).1
  obtain ⟨u,v,_⟩ := S.right.proof.mass t
  obtain ⟨w₁,w₂,w₃,w₄⟩ := S.right.proof.common s
  rw [out,raw_map,w₁,w₂,w₃,w₄,← cost_scale]
  exact raw_bound S.positive S.pos S.half u v i

theorem out_sub (s : OrderSum (weight N) j p) (r : OrderSum (weight N) j q) :
    out S i (p-q) = out S i p - out S i q := by
  have h := S.right.proof.linear₁ r s (-1)
  have neg {E : Type} [AddCommGroup E] [Module ℂ E] (x y : E) :
      (-1:ℂ) • x + y = y - x := by rw [neg_smul,one_smul,neg_add_eq_sub]
  erw [neg q p,neg (S.right.sup.y q) (S.right.sup.y p),neg (S.right.sup.z q) (S.right.sup.z p),
    neg (S.right.sup.U q) (S.right.sup.U p),neg (S.right.sup.u q) (S.right.sup.u p)] at h
  rw [out,h.1,h.2.1,h.2.2.1,h.2.2.2,raw_sub]
  rfl

theorem channel_sub (h : Cap N j f M) {R : ℝ} (u : Cap N j g R) :
    channel S i (f-g) = channel S i f - channel S i g := by
  rw [channel,coeff_sub S.positive h u,out_sub S i (coeff_sum ..) (coeff_sum ..)]
  exact view_sub (out_sup S i (coeff_sum ..)).1 (out_sup S i (coeff_sum ..)).1

end

/-! ## Absolute and integrated estimates in physical variables -/

section

open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b : ℝ} {N : ℤ} {j r : ℕ} {p q : ℤ → Paths a b}
  {C L J M δ η : ℝ}

variable {f g : Field a b} {P Q : Pair a b} {ρ : ℝ} (n : 0 < N)

open Reconstruction Assembly TwoModes
variable {Y : ℝ → ℝ → ℂ} {A B : ℝ} {D : Background Y A B}
  (S : Solver D N a b j C L J) (i : Column)

variable (h : 0 ≤ C) (v : 0 ≤ L)

include h v

theorem channel_cap (r : Cap N j f M) :
    Cap N j (channel S i f) (factor N i * (cost C L*M)) := by
  obtain ⟨e,b⟩ := out_sup S i (coeff_sum N j f)
  exact ⟨_,e,rfl,b.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (recover_coeff S.positive r) (cost_nn h v)) (fac_nn S.positive i))⟩

theorem channel_mass {R : ℝ} (r : Cap N j f M) (s : Mass N j f R) :
    Mass N j (channel S i f) (factor N i * (cost C L*R)) := by
  obtain ⟨e,_⟩ := out_sup S i (coeff_sum N j f)
  obtain ⟨_,b⟩ := out_mass S i (coeff_sum N j f)
  exact ⟨_,e,rfl,b.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mass_coeff S.positive r s) (cost_nn h v)) (fac_nn S.positive i))⟩

omit v in
theorem channel_peak {R : ℝ} (r : Cap N j f M) (s : Mass N j f R) (u : steep i = true) :
    Cap N j (channel S i f) (C*R) := by
  have a₁ := coeff_sum N j f
  have t := (order_map (long_weight N).nn (incl a b) a₁).1
  have z := (S.right.proof.peak t).1 1 (by decide)
  rw [pow_one] at z
  have e := mass_coeff S.positive r s
  have g := norm_nn (long_weight N).nn j (incl a b ∘ coeff N j f)
  have w := z.2.trans ((mul_le_of_le_one_left (mul_nonneg h g)
    (show S.η ≤ 1 from S.half.trans (by norm_num))).trans (mul_le_mul_of_nonneg_left e h))
  rcases i with (⟨k,i⟩|i|i)
  · fin_cases k
    · refine ⟨_,(out_sup S (.inl (0,i)) a₁).1,rfl,?_⟩
      change orderNorm _ _ (planeTerm N 1 i (S.right.sup.y (coeff N j f))) ≤ _
      rw [(S.right.proof.common a₁).1]
      exact (plane_bound i ⟨z.1,w⟩).2
    all_goals contradiction
  all_goals contradiction

end

end Orbit

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Orbit.coeff_view
#print axioms MigrationGeometry.Carrier.Orbit.recover_coeff
#print axioms MigrationGeometry.Carrier.Orbit.coeff_sub
#print axioms MigrationGeometry.Carrier.Orbit.coeff_zero
#print axioms MigrationGeometry.Carrier.Orbit.out_sup
#print axioms MigrationGeometry.Carrier.Orbit.out_mass
#print axioms MigrationGeometry.Carrier.Orbit.channel_sub
#print axioms MigrationGeometry.Carrier.Orbit.channel_cap
#print axioms MigrationGeometry.Carrier.Orbit.channel_mass
#print axioms MigrationGeometry.Carrier.Orbit.channel_peak
