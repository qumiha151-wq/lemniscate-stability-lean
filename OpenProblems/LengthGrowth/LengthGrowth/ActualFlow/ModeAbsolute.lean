import LengthGrowth.ActualFlow.ModeTrace
import Mathlib.Analysis.PSeries

/-! Uniform absolute majorants for both the sine series and its first
derivative, obtained without a representation theorem. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {u v : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {T R ω : ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable {l : ℝ → ℝ}

private theorem mode_pseries :
    Summable (fun i : ℕ => 1/(mode_freq i)^2) := by
  have hm : Summable (fun i : ℕ => 1/(i:ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  refine Summable.of_nonneg_of_le (fun i => by positivity) ?_
    ((summable_nat_add_iff 1).mpr hm)
  intro i
  have hg : ((i+1:ℕ):ℝ) ≤ mode_freq i := by
    push_cast
    unfold mode_freq
    have h := mul_le_mul_of_nonneg_left Real.two_le_pi (Nat.cast_nonneg (α := ℝ) i)
    linarith [Real.two_le_pi]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hg 2)

private theorem mode_abs_ineq (x y : ℝ) (hx : 1 ≤ x) :
    |x*y| ≤ (1+x^2)^2 * y^2 + 1/x^2 := by
  have h : 0 < x := zero_lt_one.trans_le hx
  have h₀ : 0 ≤ x := h.le
  rw [abs_mul,abs_of_pos h]
  have he : x*|y| = (x^2*|y|) * x⁻¹ := by field_simp
  rw [he,one_div,← inv_pow]
  have hd := sq_nonneg (x^2*|y| - x⁻¹)
  have hh : 0 ≤ x^2*y^2 := by positivity
  have hg : 0 ≤ x^4*y^2 := by positivity
  rw [sub_sq,mul_pow,sq_abs] at hd
  linarith only [hd,hh,hg,sq_nonneg y,sq_nonneg x⁻¹]

theorem UnitFlow.mode_absolute_bound (h : UnitFlow R ω l W Q)
    {a : ℝ} (ha : 0 < a) (ht : a ≤ T) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ i, ∀ t ∈ Icc a T,
      |modeValue W (mode_freq i) t| ≤ b i ∧
      |mode_freq i * modeValue W (mode_freq i) t| ≤ b i := by
  obtain ⟨B,hB,hb⟩ := h.mode_majorant ha ht
  refine ⟨_,hB.add mode_pseries,?_⟩
  intro i t ht
  have h₁ := mode_freq_ge i
  have he := (le_abs_self _).trans (hb i t ht)
  have hd := (mode_abs_ineq _ (modeValue W (mode_freq i) t) h₁).trans
    (add_le_add he (le_refl (1/(mode_freq i)^2)))
  refine ⟨le_trans ?_ hd,hd⟩
  rw [abs_mul,abs_of_pos (zero_lt_one.trans_le h₁)]
  exact le_mul_of_one_le_left (abs_nonneg _) h₁

theorem UnitFlow.mode_absolute (h : UnitFlow R ω l W Q) {t : ℝ} (ht : 0 < t) :
    Summable (fun i => |modeValue W (mode_freq i) t|) ∧
      Summable (fun i => |mode_freq i * modeValue W (mode_freq i) t|) := by
  obtain ⟨B,hB,hb⟩ := h.mode_absolute_bound ht le_rfl
  exact ⟨Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun i => (hb i t ⟨le_rfl,le_rfl⟩).1) hB,
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun i => (hb i t ⟨le_rfl,le_rfl⟩).2) hB⟩

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_absolute
