import LengthGrowth.ActualFlow.RadialSeriesCoefficient
import LengthGrowth.ActualFlow.RadialSpectrumSum
import LengthGrowth.ActualFlow.RadialProjectedPDE

noncomputable section
open Set
namespace LengthGrowth.RadialWiener.Coefficients

def moment (m : ℝ) (j : ℕ) (f : ℝ → ℂ) := ∑'n, weight (coverFreq m n)^j * ‖coeff f n‖
def hasMoment (m : ℝ) (j : ℕ) (f : ℝ → ℂ) := Summable (fun n => weight (coverFreq m n)^j * ‖coeff f n‖)

theorem moment_nonneg (m : ℝ) (j : ℕ) (f : ℝ → ℂ) : 0≤moment m j f :=
  tsum_nonneg (fun n => mul_nonneg (pow_nonneg (show 0≤weight (coverFreq m n) by unfold weight;positivity) j) (norm_nonneg _))

theorem coeff_sum {f g : ℝ → ℂ} (cf : Continuous f) (cg : Continuous g) (n : ℤ) :
    coeff (fun x => f x+g x) n=coeff f n+coeff g n := by
  simp only [coeff_integral,mul_add]
  rw [intervalIntegral.integral_add (f:=fun s=>character n s*f s) (g:=fun s=>character n s*g s)
    (((character_cont n).mul cf).intervalIntegrable ..) (((character_cont n).mul cg).intervalIntegrable ..),smul_add]

theorem moment_add (m : ℝ) (j : ℕ) {f g : ℝ → ℂ} (cf : Continuous f) (cg : Continuous g)
    (sf : hasMoment m j f) (sg : hasMoment m j g) :
    hasMoment m j (fun x => f x+g x) ∧ moment m j (fun x => f x+g x) ≤ moment m j f+moment m j g := by
  let w := fun n => weight (coverFreq m n)^j
  have wp (n) : 0≤w n := by dsimp [w,weight];positivity
  have bd (n) : w n*‖coeff (fun x => f x+g x) n‖ ≤ w n*‖coeff f n‖+w n*‖coeff g n‖ := by
    rw [coeff_sum cf cg,←mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le ..) (wp n)
  have ss : hasMoment m j (fun x => f x+g x) := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (wp n) (norm_nonneg _)) bd (sf.add sg)
  exact ⟨ss,(ss.tsum_le_tsum bd (sf.add sg)).trans_eq (sf.tsum_add sg)⟩

theorem moment_smul (m v : ℝ) (j : ℕ) (f : ℝ → ℂ) (sf : hasMoment m j f) :
    hasMoment m j (fun x => v • f x) ∧ moment m j (fun x => v • f x) = |v| * moment m j f := by
  have eqn (n) : weight (coverFreq m n)^j*‖coeff (fun x => v • f x) n‖ =
      |v| * (weight (coverFreq m n)^j*‖coeff f n‖) := by
    rw [coeff_real_smul,norm_smul,Real.norm_eq_abs]
    ring
  constructor
  · unfold hasMoment; simp_rw [eqn];exact sf.mul_left _
  · unfold moment; simp_rw [eqn]; exact tsum_mul_left

theorem moment_zero (m : ℝ) (j : ℕ) :
    hasMoment m j (fun _ => 0) ∧ moment m j (fun _ => 0)=0 := by
  simp [hasMoment,moment,coeff_integral]

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.moment_add
