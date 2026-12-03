import Mathlib.Analysis.Fourier.AddCircle
import Migration.AngularHeatGauge

noncomputable section
open MeasureTheory AddCircle
namespace MigrationGeometry.BiharmonicCircle

/-- Exact Fourier multiplier bound needed in the Jacobi smoothing estimate. -/
theorem second_multiplier {t : ℝ} (ht : 0<t) (n : ℝ) :
    |-(n^2)*Real.exp (-t*n^4)| ≤ (43/100)/Real.sqrt t := by
  let u := t*n^4
  have hx : 2*u≤Real.exp (2*u-1) := by linarith only [Real.add_one_le_exp (2*u-1)]
  have mul:=mul_le_mul_of_nonneg_right hx (sq_nonneg (Real.exp (-u)))
  have cancel : Real.exp (2*u-1)*Real.exp (-u)^2=1/Real.exp 1 := by
    rw [sq,←mul_assoc,←Real.exp_add,←Real.exp_add,show 2*u-1+-u+-u=(-1:ℝ) by ring,
      Real.exp_neg,one_div]
  rw [cancel] at mul
  have sharp : 1 / Real.exp 1 < 2*(43/100:ℝ)^2 := by
    apply (div_lt_iff₀ (Real.exp_pos _)).mpr
    have lower:=Real.sum_le_exp_of_nonneg (by norm_num : 0≤(1:ℝ)) 5
    norm_num [Finset.sum_range_succ,Nat.factorial] at lower
    linarith only [lower]
  have small : (n^2*Real.exp (-t*n^4)*Real.sqrt t)^2 < (43/100:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt ht.le,mul_pow]
    change 2*(t*n^4)*Real.exp (-(t*n^4))^2 ≤ _ at mul
    rw [neg_mul]
    nlinarith only [mul,sharp]
  rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg n),abs_of_pos (Real.exp_pos _)]
  apply (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr
  nlinarith only [small,sq_nonneg (n^2*Real.exp (-t*n^4)*Real.sqrt t-43/100)]

variable {P : ℝ} [hp : Fact (0<P)]
abbrev CircleL2 (P : ℝ) [hp : Fact (0<P)] := Lp ℂ 2 (@haarAddCircle P hp)

def freq (P : ℝ) (n : ℤ) : ℝ := 2*Real.pi*n/P

def symbol (t P : ℝ) (n : ℤ) : ℂ :=
  ((-(freq P n)^2*Real.exp (-t*(freq P n)^4):ℝ):ℂ)

private theorem mode_bound {t : ℝ} (ht : 0<t) (P : ℝ) (n : ℤ) (z : ℂ) :
    ‖symbol t P n*z‖ ≤ ((43/100)/Real.sqrt t)*‖z‖ := by
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg z)
  simpa only [symbol,Complex.norm_real,Real.norm_eq_abs] using second_multiplier ht (freq P n)

/-- The second derivative of the biharmonic heat evolution on the circle
exists in normalized physical L² for every L² datum. Both its full Fourier
formula and the smoothing estimate hold at every positive time. -/
theorem heat_second (f : CircleL2 P) {t : ℝ} (ht : 0<t) :
    ∃g : CircleL2 P, (∀n : ℤ, fourierCoeff g n=symbol t P n*fourierCoeff f n) ∧
      ‖g‖≤((43/100)/Real.sqrt t)*‖f‖ := by
  let L := @fourierBasis P hp
  let F := L.repr f
  let C : ℝ := (43/100)/Real.sqrt t
  have Cpos : 0≤C := by dsimp [C]; positivity
  have bound (n : ℤ) : ‖symbol t P n*F n‖≤C*‖F n‖ := mode_bound ht P n (F n)
  let G : lp (fun _ : ℤ=>ℂ) 2 :=
    ⟨fun n=>symbol t P n*F n,((lp.memℓp F).norm.const_mul C).mono bound⟩
  let g := L.repr.symm G
  refine ⟨g,?_,?_⟩
  · intro n
    simp only [←fourierBasis_repr]
    change L.repr (L.repr.symm G) n=symbol t P n*F n
    rw [L.repr.apply_symm_apply]
  · have h : ‖G‖ ≤ ‖(C:ℂ) • F‖ := by
      apply lp.norm_mono (by norm_num : (2:ENNReal)≠0)
      intro n
      change ‖symbol t P n*F n‖ ≤ ‖(C:ℂ)*F n‖
      simpa [norm_mul,Real.norm_eq_abs,abs_of_nonneg Cpos] using bound n
    simpa [g,G,F,L,C,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg t)] using h

end MigrationGeometry.BiharmonicCircle
#print axioms MigrationGeometry.BiharmonicCircle.heat_second
