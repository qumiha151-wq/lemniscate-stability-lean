import SolitonClassification.ComplexStressField
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.BigOperators.NatAntidiagonal

noncomputable section
open scoped BigOperators
namespace ClosedSimilarity.ComplexStress
abbrev QState (d : ℕ) := Fin d → ℂ
abbrev Tensor (d : ℕ) := (Fin d × Fin d) → Fin d → ℂ

def bil {d} (W : Tensor d) (x y : QState d) (i : Fin d) : ℂ :=
  ∑ p, W p i * x p.1 * y p.2

def coeff {d} (W : Tensor d) (u : QState d) : ℕ → QState d
  | 0 => u
  | n+1 => fun i => (∑ p : Finset.antidiagonal n,
      bil W (coeff W u p.val.1) (coeff W u p.val.2) i) / (n+1:ℂ)
termination_by n => n
decreasing_by all_goals have hp := Finset.mem_antidiagonal.mp p.property;omega

@[simp] theorem coeff_zero {d} (W : Tensor d) (u : QState d) : coeff W u 0=u := by rw [coeff]

theorem coeff_rule {d} (W : Tensor d) (u : QState d) (n : ℕ) (i : Fin d) :
    (n+1:ℂ)*coeff W u (n+1) i =
      ∑ p ∈ Finset.antidiagonal n, bil W (coeff W u p.1) (coeff W u p.2) i := by
  rw [coeff]
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  dsimp only
  rw [mul_div_cancel₀ _ hn]
  exact Finset.sum_attach (Finset.antidiagonal n) (fun p : ℕ × ℕ=>bil W (coeff W u p.1) (coeff W u p.2) i)

def mass {d} (W : Tensor d) : ℝ := 1+∑p, ‖W p‖

theorem mass_pos {d} (W : Tensor d) : 0<mass W := by
  have h : 0≤∑p, ‖W p‖ := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  unfold mass
  linarith

theorem bil_bound {d} (W : Tensor d) (x y : QState d) (i : Fin d) {X Y : ℝ}
    (hp : 0≤X) (hq : 0≤Y) (hx : ∀j, ‖x j‖≤X) (hy : ∀j, ‖y j‖≤Y) :
    ‖bil W x y i‖≤mass W*X*Y := by
  calc
    _ ≤ ∑p : Fin d × Fin d, ‖W p i*x p.1*y p.2‖ := norm_sum_le _ _
    _ ≤ ∑p : Fin d × Fin d, ‖W p‖*X*Y := by
      apply Finset.sum_le_sum
      intro p _
      rw [norm_mul,norm_mul]
      gcongr
      · exact norm_le_pi_norm (W p) i
      · exact hx _
      · exact hy _
    _ ≤ _ := by
      rw [←Finset.sum_mul,←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by unfold mass;linarith : (∑p,‖W p‖) ≤ mass W) hp) hq

/-- A pure quadratic system has geometric Taylor majorants, without a polynomial loss in the order. -/
theorem coeff_bound {d} (W : Tensor d) (u : QState d) {M : ℝ} (m : 0<M)
    (initial : ∀i, ‖u i‖≤M) (n : ℕ) (i : Fin d) :
    ‖coeff W u n i‖ ≤ M*(mass W*M)^n := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    cases n with
    | zero => simpa using initial i
    | succ n =>
      let K:=mass W*M
      have kp : 0<K := mul_pos (mass_pos W) m
      have inner (p : ℕ × ℕ) (h : p∈Finset.antidiagonal n) :
          ‖bil W (coeff W u p.1) (coeff W u p.2) i‖ ≤ M*K^(n+1) := by
        have deg := Finset.mem_antidiagonal.mp h
        have l := bil_bound W (coeff W u p.1) (coeff W u p.2) i
          (show 0≤M*K^p.1 by positivity) (show 0≤M*K^p.2 by positivity)
          (ih p.1 (by omega)) (ih p.2 (by omega))
        calc
          _ ≤ _ := l
          _ = M*K^(n+1) := by
            rw [pow_succ,←deg,pow_add]; dsimp [K];ring
      have b := (norm_sum_le (Finset.antidiagonal n) (fun p => bil W (coeff W u p.1) (coeff W u p.2) i)).trans
        (Finset.sum_le_sum inner)
      rw [←coeff_rule,norm_mul] at b
      have nn : ‖(n:ℂ)+1‖=(n:ℝ)+1 := by
        rw [←Nat.cast_succ,Complex.norm_natCast,Nat.cast_succ]
      rw [nn,Finset.sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul,Nat.cast_succ] at b
      exact (mul_le_mul_iff_right₀ (by positivity : 0<(n:ℝ)+1)).mp b

end ClosedSimilarity.ComplexStress
#print axioms ClosedSimilarity.ComplexStress.coeff_bound
