import Migration.Carrier.TwoModes.CenterBalance

/-! # Reconstruction and estimates in the full physical norm -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Assembly

section

open Frequency Evolution LongPeriod Center TwoModes PhaseLinear
variable {N R : ℤ} {η : ℝ} {j k : ℕ} {A B a b d : ℝ} {H : Tangent}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f w : ℤ → E}

def input (N R : ℤ) (η : ℝ) (k : ℕ) (f : ℤ → E) :=
  scale (Center.power R k) (low η N f)

def factor (k j : ℕ) : ℝ := 2 ^ k * 2 ^ j

theorem factor_pos (k j : ℕ) : 0 < factor k j := by unfold factor; positivity

theorem input_bound (s : Scales N R η) (t : OrderSum (weight N) j f) (k : ℕ) :
    Mixed wt 0 wt j (input N R η k f) ∧
    mixedNorm wt 0 wt j (input N R η k f) ≤ factor k j * orderNorm (weight N) j f :=
  rescale_input s t k

theorem input_identity (s : Scales N R η) (k : ℕ) (f : ℤ → E) :
    down N R k (input N R η k f) + high N η f = f := by
  have e : scale (taper R k) (input N R η k f) = low η N f := by
    funext m
    rw [scale,input,scale,smul_smul,← Complex.ofReal_mul,mul_comm,Center.power,pay_cancel,
      Complex.ofReal_one,one_smul]
  change fold N 0 (scale (taper R k) (input N R η k f)) + _ = _
  rw [e,low_high s.period s.small]

theorem input_linear (N R : ℤ) (η : ℝ) (k : ℕ) (f w : ℤ → E) (z : ℂ) :
    input N R η k (z • f + w) = z • input N R η k f + input N R η k w := by
  funext m l
  by_cases h : |waveNo N m| < η <;>
    simp [input,scale,low,h,smul_add,smul_comm _ z]

theorem input_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (V : E →L[ℂ] F)
    (N R : ℤ) (η : ℝ) (k : ℕ) (f : ℤ → E) :
    input N R η k (V ∘ f) = fun m => V ∘ input N R η k f m := by
  funext m l
  by_cases h : |waveNo N m| < η <;> simp [input,scale,low,h]

end

/-! ## Adding the two microscopic answers in physical coordinates -/

section

open Frequency Evolution LongPeriod Center TwoModes PhaseLinear
variable {N R : ℤ} {η : ℝ} {j k : ℕ} {A B a b d : ℝ} {H : Tangent}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f w : ℤ → E}

variable [CompleteSpace E] {S : Scale a b E} (T : Times S)
  (g : Dilation A B a b (TwoModes.rate N)) (c : Rate H.c A B d)

variable {U V : ℤ → Paths a b} {u v : ℤ → E}
  {L Q P K : ℝ} {y : Macro.Slot → Paths a b} {z : Macro.Slot → E}

structure Vertical (N : ℤ) (S : Scale a b E) (j : ℕ) (U : ℤ → Paths a b)
    (u : ℤ → E) (L : ℝ) : Prop where
  motion : ∀ i, Evolves (U i) (S.into (u i))
  continuous : OrderSum (weight N) j U
  time : OrderSum (weight N) j u
  space : OrderSum (weight N) (j+4) (S.out ∘ U)
  bound : orderNorm (weight N) j u + orderNorm (weight N) (j+4) (S.out ∘ U) ≤ L

omit [CompleteSpace E] in
theorem vertical_add
    (a₁ : Approx c g.clock T N j f U u L Q)
    (a₂ : Approx c g.clock T N j w V v P K) :
    Vertical N S j (U+V) (u+v) (L+P) := by
  have e : S.out ∘ (U+V) = S.out ∘ U + S.out ∘ V := by
    funext i
    simp only [Function.comp_apply,Pi.add_apply,map_add]
  obtain ⟨t,h⟩ := order_add (long_weight N) a₁.temporal a₂.temporal
  obtain ⟨s,k⟩ := order_add (long_weight N) a₁.spatial a₂.spatial
  refine ⟨?_,(order_add (long_weight N) a₁.continuous a₂.continuous).1,t,e.symm ▸ s,?_⟩
  · intro i
    rw [Pi.add_apply,Pi.add_apply,map_add]
    exact Macro.evolves_add (a₁.time i) (a₂.time i)
  rw [e]
  apply (add_le_add h k).trans
  rw [add_add_add_comm]
  exact add_le_add a₁.bound a₂.bound

theorem lhs_add (n : 0 < N) (h : OrderSum (weight N) (j+4) (S.out ∘ U))
    (l : OrderSum (weight N) (j+4) (S.out ∘ V)) (u v : ℤ → E) :
    lhs c g.clock T N (U+V) (u+v) = lhs c g.clock T N U u + lhs c g.clock T N V v := by
  let x (i : Bool) := if i then V else U
  let y (i : Bool) := if i then v else u
  have t : ∀ i, OrderSum (weight N) (j+4) (S.out ∘ x i) := by
    rintro (_|_)
    · exact h
    · exact l
  simpa only [Fintype.sum_bool,x,y,if_true,Bool.false_eq_true,if_false,add_comm V U,
    add_comm v u,add_comm (lhs _ _ _ _ V v)] using lhs_finite c g.clock T (Z := y) n t

end

/-! ## The physical horizontal estimates over the original forcing -/

section

open Frequency Evolution LongPeriod Center TwoModes PhaseLinear
variable {N R : ℤ} {η : ℝ} {j k : ℕ} {A B a b d : ℝ} {H : Tangent}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f w : ℤ → E}

variable {S : Scale a b E} (T : Times S)
  (g : Dilation A B a b (TwoModes.rate N)) (c : Rate H.c A B d)

variable {U V : ℤ → Paths a b} {u v : ℤ → E}
  {L Q P K : ℝ} {y : Macro.Slot → Paths a b} {z : Macro.Slot → E}

variable {x : Macro.Slot → E} {C D' : ℝ}

structure Planar (N : ℤ) (S : Scale a b E) (j : ℕ) (η : ℝ)
    (y : Macro.Slot → Paths a b) (z : Macro.Slot → E) (L : ℝ) : Prop where
  motion : ∀ i, Evolves (y i) (S.into (z i))
  time : ∀ r : ℕ, r ≤ 4 →
    OrderSum (bandSize N) j (jets N r z) ∧ orderNorm (bandSize N) j (jets N r z) ≤ η^r * L
  slope : OrderSum (bandSize N) j ((N:ℂ)⁻¹ • jets N 1 (S.out ∘ y)) ∧
    orderNorm (bandSize N) j ((N:ℂ)⁻¹ • jets N 1 (S.out ∘ y)) ≤ loss * L
  space : ∀ r : ℕ, r ≤ 4 →
    OrderSum (bandSize N) j (jets N (r+2) (S.out ∘ y)) ∧
    orderNorm (bandSize N) j (jets N (r+2) (S.out ∘ y)) ≤ loss * (η^r * L)

theorem planar (p : 0 ≤ η) (t : Response g T H j η x y z L Q) (l : L ≤ C) :
    Planar N S j η y z C where
  motion := t.motion
  time r a := ⟨(t.time r a).1,(t.time r a).2.trans
    (mul_le_mul_of_nonneg_left l (pow_nonneg p _))⟩
  slope := ⟨t.slope.1,t.slope.2.trans (mul_le_mul_of_nonneg_left l loss_pos.le)⟩
  space r a := ⟨(t.space r a).1,(t.space r a).2.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l (pow_nonneg p _)) loss_pos.le)⟩

theorem Vertical.mono {S : Scale a b E} (t : Vertical N S j U u L) (l : L ≤ C) :
    Vertical N S j U u C := {t with bound := t.bound.trans l}

theorem scale_bound (s : Scales N R η) (t : OrderSum (weight N) j f) (a : 0 ≤ C) (k : ℕ) :
    C * mixedNorm wt 0 wt j (input N R η k f) ≤ C * factor k j * orderNorm (weight N) j f := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (input_bound s t k).2 a

end

/-! ## The cost of all noncentral phases occurs with the reciprocal period -/

section

open Frequency Evolution LongPeriod Center TwoModes PhaseLinear
variable {N R : ℤ} {η : ℝ} {j k : ℕ} {A B a b d : ℝ} {H : Tangent}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f w : ℤ → E}

variable [CompleteSpace E] {S : Scale a b E} (T : Times S)
  (g : Dilation A B a b (TwoModes.rate N)) (c : Rate H.c A B d)

variable {U V : ℤ → Paths a b} {u v : ℤ → E}
  {L Q P K : ℝ} {y : Macro.Slot → Paths a b} {z : Macro.Slot → E}

variable {x : Macro.Slot → E} {C C' D' : ℝ}

theorem balanced_add (n : 0 < N)
    (t : OrderSum (weight N) (j+4) (S.out ∘ U))
    (h : TwoModes.Balanced g T c j f y z U u Q)
    (l : Approx c g.clock T N j w V v P K) :
    TwoModes.Balanced g T c j (f+w) y z (U+V) (u+v) (Q+K) := by
  unfold TwoModes.Balanced at *
  rw [lhs_add T g c n t l.spatial,← add_assoc,add_sub_add_comm]
  obtain ⟨s,b⟩ := order_add (long_weight N) h.1 l.residual
  exact ⟨s,b.trans (add_le_add h.2 l.small)⟩

structure Estimate (j : ℕ) (η : ℝ) (f : ℤ → E)
    (y : Macro.Slot → Paths a b) (z : Macro.Slot → E)
    (U : ℤ → Paths a b) (u : ℤ → E) (C P Q : ℝ) : Prop where
  plane : Planar N S j η y z (C * orderNorm (weight N) j f)
  micro : Vertical N S j U u (P * orderNorm (weight N) j f)
  error : TwoModes.Balanced g T c j f y z U u (Q * orderNorm (weight N) j f)

theorem estimate (s : Scales N R η) (t : OrderSum (weight N) j f)
    (b₀ : 0 ≤ C) (p : 0 ≤ L) (q : 0 ≤ D')
    (r : Response g T H j η x y z (C * mixedNorm wt 0 wt j (input N R η k f)) Q)
    (h : TwoModes.Balanced g T c j (down N R k (input N R η k f)) y z U u
      (η * D' * mixedNorm wt 0 wt j (input N R η k f)))
    (m : Approx c g.clock T N j w U u (L * mixedNorm wt 0 wt j (input N R η k f)) C')
    (a' : Approx c g.clock T N j (high N η f) V v
      (P * orderNorm (weight N) j f) ((N:ℝ)⁻¹ * K * orderNorm (weight N) j f)) :
    Estimate T g c j η f y z (U+V) (u+v)
      (C * factor k j) (L * factor k j + P) (η * (D' * factor k j) + (N:ℝ)⁻¹ * K) := by
  refine ⟨planar T g s.positive.le r (scale_bound s t b₀ _),
    (vertical_add T g c m a').mono ?_,?_⟩
  · rw [add_mul]
    exact add_le_add_left (scale_bound s t p _) _
  have e := balanced_add T g c s.period m.spatial h a'
  rw [input_identity s] at e
  refine ⟨e.1,e.2.trans ?_⟩
  rw [add_mul,← mul_assoc η]
  exact add_le_add_left (scale_bound s t (mul_nonneg s.positive.le q) _) _

end

end Assembly

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Assembly.input_identity
#print axioms MigrationGeometry.Carrier.Assembly.input_linear
#print axioms MigrationGeometry.Carrier.Assembly.input_map
#print axioms MigrationGeometry.Carrier.Assembly.vertical_add
#print axioms MigrationGeometry.Carrier.Assembly.lhs_add
#print axioms MigrationGeometry.Carrier.Assembly.planar
#print axioms MigrationGeometry.Carrier.Assembly.scale_bound
#print axioms MigrationGeometry.Carrier.Assembly.balanced_add
#print axioms MigrationGeometry.Carrier.Assembly.estimate
