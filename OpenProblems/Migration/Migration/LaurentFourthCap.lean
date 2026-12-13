import Migration.LaurentElasticEvaluation

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.Laurent
open PhysicalModes
set_option maxHeartbeats 1000000

theorem coefficient_cap {f : ℝ → ℂ} {B : ℝ}
    (h : ∀ x ∈ Icc 0 period, ‖f x‖ ≤ B) (n : ℤ) : ‖coeff f n‖ ≤ B := by
  have e : coeff f n = coeff (fun x => Field.wave (-n) x * f x) 0 := by
    rw [coeff_zero]
    change fourierCoeffOn Field.period_pos f _ = _
    rw [Field.coeff_integral,one_div]
  rw [e]
  apply mean_cap
  intro x hx
  rw [norm_mul,Field.norm_wave,one_mul]
  exact h x hx

/-- The fourth spatial derivative needs no extra stored table.
The factor only uses the original spatial bandwidth, before nonlinear products. -/
theorem derivative_cap {k : ℕ} {j : ℤ} {p : Series} (box : Box j k p)
    {u B : ℝ} (b : 0≤B) (h : ∀ x ∈ Icc 0 period, ‖value p u x‖ ≤ B) (x : ℝ) :
    ‖value (dx p) u x‖ ≤ (k:ℝ)*(2*k+1)*B := by
  let s := p.support.image Prod.snd
  have mem : ∀ n ∈ s, |n| ≤ (k:ℤ) := by
    intro n hn
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hn
    exact (box l hl).2
  have sub : s ⊆ Finset.Icc (-(k:ℤ)) k :=
    fun n hn => Finset.mem_Icc.mpr (abs_le.mp (mem n hn))
  have card : (s.card:ℝ) ≤ 2*(k:ℝ)+1 := by
    have t := Finset.card_le_card sub
    rw [Int.card_Icc] at t
    exact_mod_cast (show s.card ≤ 2*k+1 by omega)
  rw [dx,value_by_fibers]
  apply (norm_sum_le ..).trans
  apply le_trans (b:=∑ _n ∈ s, (k:ℝ)*B)
  · apply Finset.sum_le_sum
    intro n hn
    simp only [norm_mul,Complex.norm_I,one_mul,Field.norm_wave,mul_one]
    apply mul_le_mul _ (coefficient_cap h n) (norm_nonneg _) (by positivity)
    rw [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,←Int.cast_abs]
    exact_mod_cast mem n hn
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right card (by positivity : 0≤(k:ℝ)*B)).trans_eq (by ring)

end MigrationGeometry.RestartDuhamel.Laurent
#print axioms MigrationGeometry.RestartDuhamel.Laurent.derivative_cap
