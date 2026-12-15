import Migration.SeedTables

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def wave (x : ℝ) := series data x / 2^20
def model := trialPrimitive 704 52 tan
def factor := trialPrimitive 224 52 fac

theorem odd_series {l : List Mode} (odd : ∀ m ∈ l, m.1 % 2 = 1) : OddWaves (series l) := by
  intro x
  induction l with
  | nil => simp [series]
  | cons m l ih =>
    obtain ⟨k,c,s⟩ := m
    have hk : k % 2 = 1 := odd _ List.mem_cons_self
    have id : (k:ℝ)*(x+Real.pi) = (k:ℝ)*x+Real.pi+((k/2:ℕ):ℝ)*(2*Real.pi) := by
      have e : 1+((k/2:ℕ):ℝ)*2=(k:ℝ) := by exact_mod_cast (show 1+k/2*2=k by omega)
      linear_combination -Real.pi*e
    have iv := ih (fun m hm => odd m (List.mem_cons_of_mem _ hm))
    unfold series at iv ⊢
    simp only [List.map_cons,List.sum_cons,id,Real.cos_add_nat_mul_two_pi,
      Real.sin_add_nat_mul_two_pi,Real.cos_add_pi,Real.sin_add_pi,iv]
    ring

theorem odd_wave : OddWaves wave := by
  have o : ∀ m ∈ data, m.1 % 2 = 1 := by decide +kernel
  intro x
  rw [wave,odd_series o x,neg_div,wave]

theorem wave_smooth : ContDiff ℝ ∞ wave := (series_smooth data).div_const _

theorem wave_origin : wave 0 = ((1351/1024:ℚ):ℝ) := by
  have s (ms : List Mode) : series ms 0 = (((ms.map fun m=>m.2.1).sum:ℤ):ℝ) := by
    simp [series,List.map_map,Function.comp_def]
  have n : (data.map fun m=>m.2.1).sum = 1383424 := by decide +kernel
  rw [wave,s,n]
  norm_num

theorem wave_symbol (x : ℝ) :
    evalAt (-500) (baseSymbol data) x = (2:ℂ)^89 * Complex.I * ((deriv wave x:ℝ):ℂ) := by
  have b : ∀ m ∈ data, m.1 ≤ 500 := by decide +kernel
  have h : deriv wave x = seriesSlope data x / 2^20 := ((series_deriv data x).div_const _).deriv
  rw [evalAt,symbol_base_value data b,h]
  push_cast
  ring

theorem model_diff : Differentiable ℝ model := fun x => (trial_deriv 704 52 tan x).differentiableAt
theorem factor_diff : Differentiable ℝ factor := fun x => (trial_deriv 224 52 fac x).differentiableAt

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.odd_wave
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.wave_smooth
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.wave_origin
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.wave_symbol
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.model_diff
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.factor_diff
