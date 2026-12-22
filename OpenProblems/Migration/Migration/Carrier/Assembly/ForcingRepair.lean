import Migration.Carrier.Assembly.PhysicalParametrix

/-! # Exact inversion on weighted right hand sides, compatible with time inclusion -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Assembly

section

open Frequency Evolution LongPeriod
variable {w : ℤ → ℝ} {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : ℤ → E}

abbrev Space (E : Type*) [NormedAddCommGroup E] := lp (fun _ : ℤ => E) 1

def scalar (w : ℤ → ℝ) (j : ℕ) (n : ℤ) := (w n : ℂ)^j

def read (w : ℤ → ℝ) (j : ℕ) (x : Space E) (n : ℤ) := (scalar w j n)⁻¹ • x n

theorem scalar_norm (h : Weight w) (j : ℕ) (n : ℤ) :
    ‖scalar w j n‖ = w n ^ j := by
  rw [scalar,norm_pow,Complex.norm_real,Real.norm_of_nonneg (h.nn n)]

theorem scalar_ne (h : Weight w) (j : ℕ) (n : ℤ) : scalar w j n ≠ 0 :=
  pow_ne_zero j (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (h.one n)).ne')

theorem read_hasSum (h : Weight w) (j : ℕ) (x : Space E) :
    HasSum (fun n => w n ^ j * ‖read w j x n‖) ‖x‖ := by
  have a := (memℓp_gen_iff (p:=1) (by simp)).mp (lp.memℓp x)
  have b := lp.norm_eq_tsum_rpow (p:=1) (by simp) x
  simp only [ENNReal.toReal_one,one_div,inv_one,Real.rpow_one] at a b
  rw [b]
  apply a.hasSum.congr_fun
  intro n
  rw [← scalar_norm h j n,← norm_smul,read,smul_inv_smul₀ (scalar_ne h _ _)]

theorem read_spec (h : Weight w) (j : ℕ) (x : Space E) :
    OrderSum w j (read w j x) ∧ orderNorm w j (read w j x) = ‖x‖ :=
  ⟨(read_hasSum h j x).summable,(read_hasSum h j x).tsum_eq⟩

theorem read_linear (w : ℤ → ℝ) (j : ℕ) (x y : Space E) (z : ℂ) :
    read w j (z • x + y) = z • read w j x + read w j y := by
  funext n
  simp only [read,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,smul_add,smul_comm _ z]

theorem read_sub (w : ℤ → ℝ) (j : ℕ) (x y : Space E) :
    read w j (x-y) = read w j x - read w j y := by
  funext n
  simp only [read,lp.coeFn_sub,Pi.sub_apply,smul_sub]

theorem read_inj (h : Weight w) (j : ℕ) : Function.Injective (read (E:=E) w j) := by
  intro x y e
  apply lp.ext
  funext n
  have t := congrArg (scalar w j n • ·) (congrFun e n)
  simpa only [read,smul_inv_smul₀ (scalar_ne h _ _)] using t

theorem pack_exists (h : Weight w) (s : OrderSum w j f) :
    ∃ x : Space E, read w j x = f := by
  let y (n : ℤ) := scalar w j n • f n
  have a : Memℓp y 1 := by
    apply (memℓp_gen_iff (p:=1) (by simp)).mpr
    simpa only [ENNReal.toReal_one,Real.rpow_one,OrderSum,y,norm_smul,scalar_norm h] using s
  refine ⟨⟨y,a⟩,?_⟩
  funext n
  exact inv_smul_smul₀ (scalar_ne h j n) (f n)

end

/-! ## Encoding an operator close to the identity without assuming completeness of its outputs -/

section

open Frequency Evolution LongPeriod
variable {w : ℤ → ℝ} {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : ℤ → E}

variable {D : (ℤ → E) → ℤ → E}

def SequenceLinear (w : ℤ → ℝ) (j : ℕ) (D : (ℤ → E) → ℤ → E) : Prop :=
  ∀ {f g : ℤ → E}, OrderSum w j f → OrderSum w j g → ∀ z : ℂ,
    D (z • f + g) = z • D f + D g

structure Near (w : ℤ → ℝ) (j : ℕ) (D : (ℤ → E) → ℤ → E) : Prop where
  linear : SequenceLinear w j D
  small : ∀ {f}, OrderSum w j f →
    OrderSum w j (D f - f) ∧ orderNorm w j (D f - f) ≤ 1/2 * orderNorm w j f

theorem Near.range (h : Weight w) (a : Near w j D) (t : OrderSum w j f) :
    OrderSum w j (D f) ∧ orderNorm w j (D f) ≤ 3/2 * orderNorm w j f := by
  obtain ⟨v,b⟩ := a.small t
  obtain ⟨l,r⟩ := Center.order_add h v t
  rw [sub_add_cancel] at l r
  exact ⟨l,r.trans (by linarith)⟩

theorem Near.rep (h : Weight w) (a : Near w j D) :
    ∃ T : Space E →L[ℂ] Space E, (∀ x, read w j (T x) = D (read w j x)) ∧
      ‖1 - T‖ ≤ 1/2 := by
  choose F e using fun x : Space E => pack_exists h (a.range h (read_spec h j x).1).1
  have l (x y : Space E) (z : ℂ) : F (z • x + y) = z • F x + F y := by
    apply read_inj h j
    rw [e,read_linear,read_linear,e,e,a.linear (read_spec h j x).1 (read_spec h j y).1]
  have m (x y : Space E) : F (x+y) = F x + F y := by simpa using l x y 1
  have z : F 0 = 0 := by simpa using (m 0 0).symm
  let L : Space E →ₗ[ℂ] Space E := {
    toFun := F
    map_add' := m
    map_smul' := fun c x => by simpa only [add_zero,z,RingHom.id_apply] using l x 0 c }
  have b (x) : ‖L x‖ ≤ 3/2 * ‖x‖ := by
    change ‖F x‖ ≤ _
    rw [← (read_spec h j _).2,e,← (read_spec h j x).2]
    exact (a.range h (read_spec h j x).1).2
  let T := L.mkContinuous (3/2) b
  refine ⟨T,e,ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_⟩
  intro x
  change ‖x - F x‖ ≤ _
  rw [norm_sub_rev,← (read_spec h j _).2,read_sub,e,← (read_spec h j x).2]
  exact (a.small (read_spec h j x).1).2

end

/-! ## A unique linear repair of the right hand side with factor two -/

section

open Frequency Evolution LongPeriod
variable {w : ℤ → ℝ} {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : ℤ → E}

variable {D : (ℤ → E) → ℤ → E}

structure Repair (w : ℤ → ℝ) (j : ℕ) (D R : (ℤ → E) → ℤ → E) : Prop where
  linear : SequenceLinear w j R
  sum : ∀ {f}, OrderSum w j f → OrderSum w j (R f)
  bound : ∀ {f}, OrderSum w j f → orderNorm w j (R f) ≤ 2 * orderNorm w j f
  right : ∀ {f}, OrderSum w j f → D (R f) = f
  left : ∀ {f}, OrderSum w j f → R (D f) = f

open Classical in
def pack (h : Weight w) (j : ℕ) (f : ℤ → E) : Space E :=
  if t : OrderSum w j f then (pack_exists h t).choose else 0

theorem read_pack (h : Weight w) (t : OrderSum w j f) : read w j (pack h j f) = f := by
  rw [pack,dif_pos t]
  exact (pack_exists h t).choose_spec

theorem pack_read (h : Weight w) (j : ℕ) (x : Space E) : pack h j (read w j x) = x :=
  read_inj h j (read_pack h (read_spec h j x).1)

theorem pack_linear (h : Weight w) (t : OrderSum w j f) (s : OrderSum w j g) (z : ℂ) :
    pack h j (z • f + g) = z • pack h j f + pack h j g := by
  rw [← read_pack h t,← read_pack h s,← read_linear,pack_read,pack_read,pack_read]

theorem linear_mem (h : Weight w) (t : OrderSum w j f) (s : OrderSum w j g) (z : ℂ) :
    OrderSum w j (z • f + g) := by
  rw [← read_pack h t,← read_pack h s,← read_linear]
  exact (read_spec h j _).1

theorem Near.repair [CompleteSpace E] (h : Weight w) (a : Near w j D) :
    ∃ R, Repair w j D R := by
  obtain ⟨T,e,m⟩ := a.rep h
  have u : IsUnit T := by
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one (m.trans_lt (by norm_num))
  obtain ⟨U,rfl⟩ := u
  let V := (U⁻¹).val
  have r (x : Space E) : U.val (V x) = x := by
    change (U.val * (U⁻¹).val) x = x
    rw [U.mul_inv]
    rfl
  have l (x : Space E) : V (U.val x) = x := by
    change ((U⁻¹).val * U.val) x = x
    rw [U.inv_mul]
    rfl
  refine ⟨fun f => read w j (V (pack h j f)),?_,fun _ => (read_spec h j _).1,?_,?_,?_⟩
  · intro f g t s z
    dsimp only
    rw [pack_linear h t s,map_add,map_smul,read_linear]
  · intro f t
    let x := pack h j f
    have v := (1-U.val).le_of_opNorm_le m (V x)
    change ‖V x - U.val (V x)‖ ≤ _ at v
    rw [r] at v
    have q := (norm_sub_norm_le (V x) x).trans v
    rw [(read_spec h j _).2,← read_pack h t,pack_read,(read_spec h j _).2]
    change ‖V x‖ ≤ 2 * ‖x‖
    linarith
  · intro f t
    rw [← e,r,read_pack h t]
  intro f t
  rw [← read_pack h t,← e,pack_read,l]

end

/-! ## Compatibility survives exact inversion on the forcing side -/

section

open Frequency Evolution LongPeriod
variable {w : ℤ → ℝ} {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : ℤ → E}

variable {D : (ℤ → E) → ℤ → E}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {T : E →L[ℂ] F}
  {B V : (ℤ → F) → ℤ → F} {R : (ℤ → E) → ℤ → E}

theorem order_map {I : Type*} {u : I → ℝ} (p : ∀ i, 0 ≤ u i) (T : E →L[ℂ] F)
    {x : I → E} (s : OrderSum u j x) :
    OrderSum u j (T ∘ x) ∧ orderNorm u j (T ∘ x) ≤ ‖T‖ * orderNorm u j x := by
  have e (i) : u i ^ j * ‖(T ∘ x) i‖ ≤ ‖T‖ * (u i ^ j * ‖x i‖) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (T.le_opNorm _) (pow_nonneg (p i) _)
  have a := s.hasSum.mul_left ‖T‖
  have b := a.summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg (p i) _) (norm_nonneg _)) e
  exact ⟨b,hasSum_le e b.hasSum a⟩

def Intertwines (w : ℤ → ℝ) (j : ℕ) (T : E →L[ℂ] F)
    (D : (ℤ → E) → ℤ → E) (B : (ℤ → F) → ℤ → F) :=
  ∀ {f : ℤ → E}, OrderSum w j f → T ∘ D f = B (T ∘ f)

theorem Repair.agree (h : Weight w) (a : Repair w j D R) (b : Repair w j B V)
    (s : Intertwines w j T D B) : Intertwines w j T R V := by
  intro f t
  have e := s (a.sum t)
  rw [a.right t] at e
  rw [e,b.left (order_map h.nn T (a.sum t)).1]

end

end Assembly

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Assembly.read_spec
#print axioms MigrationGeometry.Carrier.Assembly.read_inj
#print axioms MigrationGeometry.Carrier.Assembly.pack_exists
#print axioms MigrationGeometry.Carrier.Assembly.Near.rep
#print axioms MigrationGeometry.Carrier.Assembly.Near.repair
#print axioms MigrationGeometry.Carrier.Assembly.Repair.agree
