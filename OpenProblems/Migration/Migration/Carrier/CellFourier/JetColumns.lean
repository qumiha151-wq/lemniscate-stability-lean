import Migration.Carrier.CellFourier.PhysicalProduct

/-! # Small inputs for all twenty-four real columns of the remaining differential -/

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

open TwoModes Assembly
variable (N : ℤ) {η : ℝ} {y z : Macro.Slot → E}
  {Y : Macro.Slot → Paths a b} {U : ℤ → Paths a b}

abbrev Column := (Fin 3 × Bool) ⊕ (Fin 6 × Bool) ⊕ Fin 6

def planeTerm (N : ℤ) (d : ℕ) (i : Bool) (x : Macro.Slot → E) (n : ℤ) :=
  jets N d x (i,n)

def scalarTerm (N : ℤ) (d : ℕ) (x : ℤ → E) (n : ℤ) := symbolN N n ^ d • x n

def smallPlane (N : ℤ) (y z : Macro.Slot → E) (i : Bool) : Fin 3 → (ℤ → E)
  | 0 => (N:ℂ)⁻¹ • ((N:ℂ)⁻¹ • planeTerm N 1 i y)
  | 1 => (N:ℂ)⁻¹ • planeTerm N 2 i y
  | 2 => (N:ℂ)⁻¹ • planeTerm N 0 i z

def higherPlane (N : ℤ) (y z : Macro.Slot → E) (i : Bool) : Fin 6 → (ℤ → E)
  | 0 => planeTerm N 3 i y
  | 1 => planeTerm N 4 i y
  | 2 => planeTerm N 5 i y
  | 3 => planeTerm N 6 i y
  | 4 => planeTerm N 1 i z
  | 5 => planeTerm N 2 i z

def microTerm (N : ℤ) (u v : ℤ → E) : Fin 6 → (ℤ → E)
  | 0 => (N:ℂ)⁻¹ • scalarTerm N 0 u
  | 1 => (N:ℂ)⁻¹ • scalarTerm N 1 u
  | 2 => (N:ℂ)⁻¹ • scalarTerm N 2 u
  | 3 => (N:ℂ)⁻¹ • scalarTerm N 3 u
  | 4 => (N:ℂ)⁻¹ • scalarTerm N 4 u
  | 5 => (N:ℂ)⁻¹ • v

def entry (N : ℤ) (y z : Macro.Slot → E) (u v : ℤ → E) : Column → ℤ → E
  | .inl (r,i) => smallPlane N y z i r
  | .inr (.inl (r,i)) => higherPlane N y z i r
  | .inr (.inr r) => microTerm N u v r

theorem entry_linear (y z y' z' : Macro.Slot → E) (u v u' v' : ℤ → E) (w : ℂ) (p : Column) :
    entry N (w • y+y') (w • z+z') (w • u+u') (w • v+v') p =
      w • entry N y z u v p + entry N y' z' u' v' p := by
  funext n
  rcases p with (⟨r,i⟩ | ⟨r,i⟩ | r) <;> fin_cases r <;>
    simp [entry,smallPlane,higherPlane,microTerm,planeTerm,scalarTerm,jets,smul_add,smul_comm _ w]

theorem entry_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (M : E →L[ℂ] F)
    (y z : Macro.Slot → E) (u v : ℤ → E) (p : Column) :
    M ∘ entry N y z u v p = entry N (M ∘ y) (M ∘ z) (M ∘ u) (M ∘ v) p := by
  funext n
  rcases p with (⟨r,i⟩ | ⟨r,i⟩ | r) <;> fin_cases r <;>
    simp [entry,smallPlane,higherPlane,microTerm,planeTerm,scalarTerm,jets]

end

/-! ## Bounds for spatial derivatives and the reciprocal period -/

section

open Frequency Evolution LongPeriod
variable {a b : ℝ} {N : ℤ} {j : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (T : Times S)
  {p q : ℤ → Paths a b} {u v : ℤ → E} {C L : ℝ}
  {f g : ℝ → ℝ → ℂ}

open TwoModes Assembly
variable {η : ℝ} {y z : Macro.Slot → E}
  {Y : Macro.Slot → Paths a b} {U : ℤ → Paths a b}

variable {r : ℕ}

def Bounded (N : ℤ) (j : ℕ) (x : ℤ → E) (C : ℝ) :=
  OrderSum (weight N) j x ∧ orderNorm (weight N) j x ≤ C

omit [NormedSpace ℂ E] in
theorem Bounded.mono (t : Bounded N j u C) (l : C ≤ L) : Bounded N j u L :=
  ⟨t.1,t.2.trans l⟩

theorem Bounded.step (n : 0 < N) (t : Bounded N j u C) :
    Bounded N j ((N:ℂ)⁻¹ • u) ((N:ℝ)⁻¹ * C) := by
  have e : ‖(N:ℂ)⁻¹‖ = (N:ℝ)⁻¹ := by
    rw [norm_inv,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  obtain ⟨a,b⟩ := PhaseLinear.order_ratio (g:=(N:ℂ)⁻¹ • u) (c:=(N:ℝ)⁻¹) t.1
    (fun i => by rw [Pi.smul_apply,norm_smul,e])
  exact ⟨a,b.trans_le (mul_le_mul_of_nonneg_left t.2 (by positivity))⟩

theorem plane_bound (i : Bool)
    (t : OrderSum (bandSize N) j (jets N r y) ∧ orderNorm (bandSize N) j (jets N r y) ≤ C) :
    Bounded N j (planeTerm N r i y) C :=
  let a := component_bound t.1 i
  ⟨a.1,a.2.trans t.2⟩

theorem scalar_bound (h : r ≤ 4) (t : OrderSum (weight N) (j+4) u) :
    Bounded N j (scalarTerm N r u) (orderNorm (weight N) (j+4) u) := by
  have b (i) : weight N i ^ j * ‖scalarTerm N r u i‖ ≤ weight N i ^ (j+4) * ‖u i‖ := by
    rw [scalarTerm,norm_smul,norm_pow,symbolN_norm,← mul_assoc,pow_add]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (pow_pos (weight_pos _ _) _).le) (norm_nonneg _)
    exact (pow_le_pow_left₀ (abs_nonneg _) (show |waveNo N i| ≤ weight N i by
      unfold weight; linarith) r).trans (pow_le_pow_right₀ (weight_one _ _) h)
  have a := t.of_nonneg_of_le (fun i => mul_nonneg (pow_pos (weight_pos _ _) _).le (norm_nonneg _)) b
  exact ⟨a,a.tsum_le_tsum b t⟩

def allowance := loss + 1

theorem allowance_pos : 0 < allowance := add_pos loss_pos zero_lt_one
theorem allowance_one : 1 ≤ allowance := le_add_of_nonneg_left loss_pos.le
theorem allowance_loss : loss ≤ allowance := le_add_of_nonneg_right zero_le_one

end

/-! ## Only high derivatives use the small width in the lower terms -/

section

open Frequency Evolution LongPeriod
variable {a b : ℝ} {N : ℤ} {j : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (T : Times S)
  {p q : ℤ → Paths a b} {u v : ℤ → E} {C L : ℝ}
  {f g : ℝ → ℝ → ℂ}

open TwoModes Assembly
variable {η : ℝ} {y z : Macro.Slot → E}
  {Y : Macro.Slot → Paths a b} {U : ℤ → Paths a b}

variable {r : ℕ}

variable (n : 0 < N) (t : Planar N S j η Y z C) (w : Assembly.Vertical N S j U v L)

include t

theorem plane_nn : 0 ≤ C := by
  have l := (t.time 0 (by decide)).2
  rw [pow_zero,one_mul] at l
  exact (norm_nn (fun i => (band_pos N i).le) _ _).trans l

include n in
theorem small_bound (i : Bool) (r : Fin 3) :
    Bounded N j (smallPlane N (S.out ∘ Y) z i r) ((N:ℝ)⁻¹ * (allowance * C)) := by
  have p := plane_nn t
  have a := mul_le_mul_of_nonneg_right allowance_loss p
  have b := le_mul_of_one_le_left p allowance_one
  fin_cases r
  · have e := component_bound t.slope.1 i
    exact Bounded.step n ⟨e.1,e.2.trans (t.slope.2.trans a)⟩
  · apply Bounded.step n
    have h := plane_bound i (t.space 0 (by decide))
    rw [pow_zero,one_mul] at h
    exact h.mono a
  · apply Bounded.step n
    have h := plane_bound i (t.time 0 (by decide))
    rw [pow_zero,one_mul] at h
    exact h.mono b

theorem high_bound (e : 0 < η) (l : η ≤ 1/2) (i : Bool) (r : Fin 6) :
    Bounded N j (higherPlane N (S.out ∘ Y) z i r) (allowance * (η*C)) := by
  have p := plane_nn t
  have v (d : ℕ) (h : 1 ≤ d) : η^d * C ≤ η*C :=
    mul_le_mul_of_nonneg_right (by simpa only [pow_one] using pow_le_pow_of_le_one e.le (show η ≤ 1 by linarith) h) p
  have a (d : ℕ) (h : 1 ≤ d) (s : d ≤ 4) :=
    (plane_bound i (t.space d s)).mono
      (mul_le_mul allowance_loss (v d h) (mul_nonneg (pow_nonneg e.le _) p) allowance_pos.le)
  have b (d : ℕ) (h : 1 ≤ d) (s : d ≤ 4) :=
    (plane_bound i (t.time d s)).mono
      ((v d h).trans (le_mul_of_one_le_left (mul_nonneg e.le p) allowance_one))
  fin_cases r
  · exact a 1 le_rfl (by decide)
  · exact a 2 (by decide) (by decide)
  · exact a 3 (by decide) (by decide)
  · exact a 4 (by decide) le_rfl
  · exact b 1 le_rfl (by decide)
  exact b 2 (by decide) (by decide)

end

/-! ## Uniform lower-order allowance for every scalar input -/

section

open Frequency Evolution LongPeriod
variable {a b : ℝ} {N : ℤ} {j : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (T : Times S)
  {p q : ℤ → Paths a b} {u v : ℤ → E} {C L : ℝ}
  {f g : ℝ → ℝ → ℂ}

open TwoModes Assembly
variable {η : ℝ} {y z : Macro.Slot → E}
  {Y : Macro.Slot → Paths a b} {U : ℤ → Paths a b}

variable {r : ℕ}

variable (n : 0 < N) (t : Planar N S j η Y z C) (w : Assembly.Vertical N S j U v L)

include w

theorem micro_nn : 0 ≤ L :=
  (add_nonneg (norm_nn (long_weight N).nn _ _) (norm_nn (long_weight N).nn _ _)).trans w.bound

include n

theorem micro_bound (r : Fin 6) :
    Bounded N j (microTerm N (S.out ∘ U) v r) ((N:ℝ)⁻¹ * L) := by
  have a := (le_add_of_nonneg_left (norm_nn (long_weight N).nn j v)).trans w.bound
  have b := (le_add_of_nonneg_right (norm_nn (long_weight N).nn (j+4) (S.out ∘ U))).trans w.bound
  have h (k : ℕ) (p : k ≤ 4) := ((scalar_bound p w.space).mono a).step n
  fin_cases r
  · exact h 0 (by decide)
  · exact h 1 (by decide)
  · exact h 2 (by decide)
  · exact h 3 (by decide)
  · exact h 4 le_rfl
  exact Bounded.step n ⟨w.time,b⟩

include t

theorem entry_bound (e : 0 < η) (l : η ≤ 1/2) (p : Column) :
    Bounded N j (entry N (S.out ∘ Y) z (S.out ∘ U) v p) (extraCost allowance η C L N) := by
  have a := plane_nn t
  have b := micro_nn w
  have c : 0 ≤ (N:ℝ)⁻¹ := by positivity
  have d := allowance_pos.le
  unfold extraCost
  rcases p with (⟨r,i⟩ | ⟨r,i⟩ | r)
  · apply (small_bound n t i r).mono
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right b) c).trans (le_add_of_nonneg_left (mul_nonneg e.le a))) d
  · apply (high_bound t e l i r).mono
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) d
  apply (micro_bound n w r).mono
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) allowance_one)
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left a) c)
    (le_add_of_nonneg_left (by positivity))

end

end CellFourier

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.CellFourier.entry_linear
#print axioms MigrationGeometry.Carrier.CellFourier.entry_map
#print axioms MigrationGeometry.Carrier.CellFourier.Bounded.step
#print axioms MigrationGeometry.Carrier.CellFourier.scalar_bound
#print axioms MigrationGeometry.Carrier.CellFourier.small_bound
#print axioms MigrationGeometry.Carrier.CellFourier.high_bound
#print axioms MigrationGeometry.Carrier.CellFourier.micro_bound
#print axioms MigrationGeometry.Carrier.CellFourier.entry_bound
