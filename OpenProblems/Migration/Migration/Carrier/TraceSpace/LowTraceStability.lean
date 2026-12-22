import Migration.Carrier.TraceSpace.TraceSolution

/-! # Uniform critical stability for nonzero initial errors on regular periodic backgrounds -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TraceSpace

section
open Wiener Comparison Damped Corrector
variable {a b H M K A B D R L δ ρ η : ℝ} {N : ℤ} {i j : ℕ}
variable {f g u v W : Wiener.Field a b}

open Evolution Frequency LongPeriod
variable {l : a ≤ b} {φ : ℝ → ℂ} {μ S C : ℝ} {V α : Wiener.Field a b}
  {Z : BaseJet a b} {T : Action a b}

theorem cap_to_joint (w : Cap N j f A) (l : a ≤ b) (t : Icc a b ⊆ Icc 0 S)
    (r : 1 ≤ R) : Joint N j R f ((1+S)*A) := by
  have x := (t (left_mem_Icc.mpr l)).1
  have y := (t (right_mem_Icc.mpr l)).2
  have s : 0 ≤ S := x.trans (l.trans y)
  have h := w.nn
  refine ⟨w.enlarge ((le_mul_of_one_le_left h (by linarith : 1 ≤ 1+S)).trans
    (le_mul_of_one_le_left (by positivity) r)),?_⟩
  obtain ⟨p,d,g,e⟩ := w
  have m := dominated (M:=b-a) (q:=incl a b ∘ p) d (fun i => incl_bound l (p i))
  refine ⟨p,d,g,m.2.trans ?_⟩
  exact mul_le_mul (by linarith) e (norm_nn (long_weight N).nn _ _) (by positivity)

theorem Size.enlarge (p : Size N L R f A B) (x : A ≤ C) (y : B ≤ H)
    (r : 0 ≤ R) (s : 0 < L) : Size N L R f C H :=
  ⟨p.trace.enlarge x,fun i k => (p.jets i k).enlarge r (mul_le_mul_of_nonneg_left y (gain_nn s _))⟩

theorem Solution.enlarge (p : Solution l N L R φ Z V u A B) (x : A ≤ C) (y : B ≤ H)
    (r : 0 ≤ R) (s : 0 < L) : Solution l N L R φ Z V u C H :=
  ⟨p.size.enlarge x y r s,p.regular,p.initial,p.positive,p.equation⟩

theorem swell_bound (l : a ≤ b) (t : Icc a b ⊆ Icc 0 S) (m : 0 ≤ μ) :
    swell a b μ ≤ exp (μ*S) := by
  have x := (t (left_mem_Icc.mpr l)).1
  have y := (t (right_mem_Icc.mpr l)).2
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) m)

end

/-! ## Pick damping and the small radius before seeing the initial high norm -/

section
open Wiener Comparison Damped Corrector
variable {a b H M K A B D R L δ ρ η : ℝ} {N : ℤ} {i j : ℕ}
variable {f g u v W : Wiener.Field a b}

open Evolution Frequency LongPeriod
variable {l : a ≤ b} {φ : ℝ → ℂ} {μ S C : ℝ} {V α : Wiener.Field a b}
  {Z : BaseJet a b} {T : Action a b}

def budget (S μ H B K C : ℝ) := 65 + exp (μ*S)*(combined H B*(2*overhead K C))

theorem choose_scale (K C H B D : ℝ) :
    ∃ L, D ≤ L ∧ 2 ≤ L ∧ 16*(L⁻¹*K) ≤ 1/2 ∧ C*(L⁻¹+L⁻¹)*combined H B ≤ 1/2 := by
  let L := max D (max 2 (max (32*K) (4*C*combined H B)))
  have g := le_max_left D (max 2 (max (32*K) (4*C*combined H B)))
  have w : max 2 (max (32*K) (4*C*combined H B)) ≤ L := le_max_right _ _
  have t := max_le_iff.mp w
  have l := t.1
  have y := max_le_iff.mp t.2
  have p : 0 < L := by linarith
  refine ⟨L,g,l,?_,?_⟩
  · rw [show 16*(L⁻¹*K) = (16*K)/L by rw [div_eq_mul_inv]; ring,div_le_iff₀ p]
    linarith [y.1]
  rw [show C*(L⁻¹+L⁻¹)*combined H B = (2*C*combined H B)/L by rw [div_eq_mul_inv]; ring,
    div_le_iff₀ p]
  linarith [y.2]

theorem budget_bound (l : a ≤ b) (t : Icc a b ⊆ Icc 0 S) (m : 0 ≤ μ)
    (c : 0 ≤ C) (p : 0 ≤ A) (h : 0 ≤ H) (q : 0 ≤ B) (K : ℝ) :
    let M := 2 * overhead K C * A
    65*A + swell a b μ * (combined H B*M) ≤ budget S μ H B K C*A ∧
    A + swell a b μ*(H*M) ≤ budget S μ H B K C*A ∧
    A + swell a b μ*(B*M) ≤ budget S μ H B K C*A := by
  intro M
  have w : 0 ≤ M := by unfold M overhead; positivity
  have e := swell_bound l t m
  have g : 0 ≤ swell a b μ := (exp_pos _).le
  have u : 0 ≤ combined H B := by unfold combined; positivity
  have z := mul_le_mul_of_nonneg_right e (mul_nonneg u w)
  have y : 65*A + swell a b μ*(combined H B*M) ≤ budget S μ H B K C*A := by
    unfold budget
    exact (add_le_add le_rfl z).trans (le_of_eq (by unfold M; ring))
  have d {x : ℝ} (v : x ≤ combined H B) :
      A+swell a b μ*(x*M) ≤ budget S μ H B K C*A :=
    (add_le_add (by linarith) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right v w) g)).trans y
  exact ⟨y,d (by unfold combined; linarith),d (by unfold combined; linarith)⟩

end

/-! ## Existence and stability from a small first-order trace and arbitrary finite fifth norm -/

section
open Wiener Comparison Damped Corrector
variable {a b H M K A B D R L δ ρ η : ℝ} {N : ℤ} {i j : ℕ}
variable {f g u v W : Wiener.Field a b}

open Evolution Frequency LongPeriod
variable {l : a ≤ b} {φ : ℝ → ℂ} {μ S C : ℝ} {V : Wiener.Field a b}
  {Z : BaseJet a b} {T : Action a b}

variable {α : Site → ℝ}

def Stable (S K L D η : ℝ) (α : Site → ℝ) : Prop :=
  ∀ {a b} (l : a ≤ b), Icc a b ⊆ Icc 0 S → ∀ {N : ℤ}, 0 < N →
    ∀ {Z : BaseJet a b} {V : Wiener.Field a b} {φ : ℝ → ℂ} {A B : ℝ},
      Bounded N 4 Z K → coeff Z = material α N →
      0 < A → A ≤ η → Cap N 1 (original V Z) A → Static N 1 φ A → Static N 5 φ B →
      ∃ R, 1 ≤ R ∧ ∃ u, Solution l N L R φ Z V u (D*A) (D*A)

theorem uniform_trace (s : 0 ≤ S) (k : 1 ≤ K) (x : StrongInverse S 1 α) :
    ∃ L D η, 2 ≤ L ∧ 0 < D ∧ 0 < η ∧ Stable S K L D η α := by
  obtain ⟨d,B,H,L₀,v,b₀,h₀,_,o⟩ := x
  obtain ⟨C,c₀,c⟩ := critical_bound (zero_le_one.trans k)
  obtain ⟨L,w,j,r,g⟩ := choose_scale K C H B L₀
  have l₁ : 1 ≤ L := by linarith
  have l₀ := zero_lt_one.trans_le l₁
  let μ := d*L^4
  have m : 0 ≤ μ := by unfold μ; positivity
  let D := budget S μ H B K C * (1+S)
  have d₀ : 0 < D := by unfold D budget combined overhead; positivity
  refine ⟨L,D,L⁻¹/D,j,d₀,by positivity,?_⟩
  intro a b l t N n Z V φ A G z e p q f u y
  let E := (1+S)*A
  have a₀ : 0 < E := by unfold E; positivity
  have i : A ≤ E := le_mul_of_one_le_left p.le (le_add_of_nonneg_right s)
  obtain ⟨R,o₁,U,p₀⟩ := seed_exists l l₁ n (u.enlarge i) y a₀
  obtain ⟨T,z₀⟩ := o L w l t n
  rw [← e] at z₀
  have r₀ := zero_lt_one.trans_le o₁
  have t₀ : Range L R L⁻¹ :=
    ⟨j,r₀,by positivity,by rw [inv_le_iff_one_le_mul₀ l₀]; linarith⟩
  have b₁ := budget_bound l t m c₀ a₀.le h₀ b₀ K
  have u₀ : budget S μ H B K C*E = D*A := by unfold D E; ring
  have l₂ : D*A ≤ L⁻¹ := by rw [mul_comm]; exact (le_div_iff₀ d₀).mp q
  let M := 2*overhead K C*E
  have small : 65*E + swell a b μ*(combined H B*M) ≤ L⁻¹ := b₁.1.trans (u₀.trans_le l₂)
  have k₁ : 65*E ≤ L⁻¹ := (le_add_of_nonneg_right (by
    unfold swell combined M overhead; positivity)).trans small
  obtain ⟨v,v₀⟩ := trace_solve p₀ n t₀ z r c k₁ z₀ m small g (cap_to_joint f l t o₁)
    c₀ (by unfold M; linarith)
  exact ⟨R,o₁,v,v₀.enlarge (b₁.2.1.trans_eq u₀) (b₁.2.2.trans_eq u₀) r₀.le l₀⟩

end

end TraceSpace

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TraceSpace.cap_to_joint
#print axioms MigrationGeometry.Carrier.TraceSpace.Solution.enlarge
#print axioms MigrationGeometry.Carrier.TraceSpace.choose_scale
#print axioms MigrationGeometry.Carrier.TraceSpace.budget_bound
#print axioms MigrationGeometry.Carrier.TraceSpace.uniform_trace
