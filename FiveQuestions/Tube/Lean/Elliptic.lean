module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Consequences of the elliptic return estimates. The label is not
assumed to be rational at the template. -/
public noncomputable section
open Finset
namespace FiveQuestions.Elliptic

theorem drift (p : ℕ → ℝ) (d : ℝ) (s n : ℕ)
    (h : ∀ i : ℕ, i < s+n → d ≤ p (i+1) - p i) :
    n*d ≤ p (s+n) - p s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := ih (fun i hi => h i (by omega))
    have h₂ := h (s+n) (by omega)
    rw [Nat.add_succ s, Nat.cast_succ]
    linarith

theorem two_blocks (p θ : ℕ → ℝ) (H : ℕ) (d e : ℝ)
    (hd : ∀ i : ℕ, i < 2*H → d ≤ p (i+1) - p i)
    (he : ∀ i : ℕ, i < 2*H → |θ (i+1) - θ i - p i| ≤ e) :
    H^2*d - 2*H*e ≤ θ (2*H) - 2*θ H + θ 0 := by
  have step : ∀ n, n ≤ H →
      n*(H*d-2*e) ≤ θ (n+H) - θ H - (θ n - θ 0) := by
    intro n
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro hn
      have h₁ := drift p d n H (fun i hi => hd i (by omega))
      have h₂ := (abs_le.mp (he (n+H) (by omega))).1
      have h₃ := (abs_le.mp (he n (by omega))).2
      rw [Nat.succ_add, Nat.cast_succ]
      linarith [ih (by omega)]
  rw [two_mul H]
  linarith [step H le_rfl]

theorem drift_obstruction {p θ : ℕ → ℝ} {H : ℕ} {d e a : ℝ}
    (hd : ∀ i : ℕ, i < 2*H → d ≤ p (i+1) - p i)
    (he : ∀ i : ℕ, i < 2*H → |θ (i+1) - θ i - p i| ≤ e)
    (ht : ∀ i, |θ i| ≤ a) :
    H^2*d ≤ 4*a + 2*H*e := by
  linarith only [two_blocks p θ H d e hd he,
    (abs_le.mp (ht (2*H))).2, (abs_le.mp (ht H)).1, (abs_le.mp (ht 0)).2]

theorem fixed_angle_twist {Ω₁ Ω₂ A B φ₁ φ₂ : ℝ}
    (hφ : φ₁ ≠ 0) (h₁ : φ₁ = Ω₁/2 + A) (h₂ : φ₂ = Ω₂/2 + B) :
    Ω₂ - Ω₁*φ₂/φ₁ = -2*(B-A*φ₂/φ₁) := by
  field_simp
  linear_combination 2*φ₂*h₁ - 2*φ₁*h₂

theorem signed_step {Ω Ω₀ r τ : ℝ}
    (hr : 0 < r) (ht : τ ≠ 0)
    (h : |Ω-Ω₀-τ*r^2| ≤ |τ| * r^2/2) :
    0 < (Ω-Ω₀)*τ := by
  rcases lt_or_gt_of_ne ht with h₁|h₁
  · rw [abs_of_neg h₁] at h
    apply mul_pos_of_neg_of_neg _ h₁
    linarith [(abs_le.mp h).2,
      mul_neg_of_neg_of_pos h₁ (show 0 < r^2 by positivity)]
  · rw [abs_of_pos h₁] at h
    apply mul_pos _ h₁
    linarith [(abs_le.mp h).1,
      mul_pos h₁ (show 0 < r^2 by positivity)]

theorem signed_mean {m : ℕ} (hm : 0 < m) (u : ℕ → ℝ) (ρ ρ₀ τ : ℝ)
    (h : ∀ j ∈ range m, 0 < (u j-ρ₀)*τ)
    (hu : ∑ j ∈ range m, u j = m*ρ) :
    0 < (ρ-ρ₀)*τ := by
  have h₀ : 0 < ∑ j ∈ range m, (u j-ρ₀)*τ :=
    sum_pos h (nonempty_range_iff.mpr hm.ne')
  rw [← sum_mul, sum_sub_distrib, hu, sum_const, card_range, nsmul_eq_mul] at h₀
  apply pos_of_mul_pos_right _ (show 0 ≤ (m:ℝ) by positivity)
  linarith

/-- Any connected set containing the template inside its tube is
a singleton, even if the template itself has an irrational label. -/
theorem no_connected_deformation {X : Type*} [TopologicalSpace X]
    {S : Set X} (hs : IsPreconnected S) (c : X) (hc : c ∈ S)
    (ρ : X → ℝ) (hr : ContinuousOn ρ S)
    (h : ∀ x ∈ S, x ≠ c → ρ x ≠ ρ c ∧ ρ x ∈ Set.range ((↑) : ℚ → ℝ)) :
    S = {c} := by
  have no : ∀ y, Irrational y → y ≠ ρ c → y ∈ ρ '' S → False := by
    rintro y hy hn ⟨x,hx,rfl⟩
    exact hy (h x hx (fun e => hn (congrArg ρ e))).2
  apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr hc)
  intro x hx
  change x = c
  by_contra he
  rcases lt_or_gt_of_ne (h x hx he).1 with hl|hl
  · obtain ⟨y,hy,hxy,hyc⟩ := exists_irrational_btwn hl
    exact no _ hy hyc.ne (hs.intermediate_value hx hc hr ⟨hxy.le,hyc.le⟩)
  · obtain ⟨y,hy,hcy,hyx⟩ := exists_irrational_btwn hl
    exact no _ hy hcy.ne' (hs.intermediate_value hc hx hr ⟨hcy.le,hyx.le⟩)

theorem normal_width {a b u v d : ℝ}
    (ha : a ≤ u) (hb : v ≤ -a) (hu : |u-b| ≤ d) (hv : |v-b| ≤ d) :
    a ≤ d := by linarith [(abs_le.mp hu).2, (abs_le.mp hv).1]

theorem perturbation_budget {m R : ℝ} (hr : 0 < R) (hm : 0 ≤ m)
    (hb : m*R^4 ≤ 1) :
    (m^2/R^3)^2*R^31 ≤ R^9 := by
  have h : (m*R^4)^4 ≤ 1 := by
    simpa using pow_le_pow_left₀ (by positivity) hb 4
  calc
    _ = (m*R^4)^4 * R^9 := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) h

#print axioms drift
#print axioms two_blocks
#print axioms drift_obstruction
#print axioms fixed_angle_twist
#print axioms signed_step
#print axioms signed_mean
#print axioms no_connected_deformation
#print axioms normal_width
#print axioms perturbation_budget
end FiveQuestions.Elliptic
