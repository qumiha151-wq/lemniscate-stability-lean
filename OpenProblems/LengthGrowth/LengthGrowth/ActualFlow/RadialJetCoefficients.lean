import LengthGrowth.ActualFlow.RadialPhysicalProduct
import LengthGrowth.ActualFlow.RadialProjectedPDE
import LengthGrowth.ActualFlow.RadialProductOrders

noncomputable section
open scoped ContDiff
namespace LengthGrowth.RadialWiener.Coefficients

def angularJet (m : ℝ) (H : ℝ → ℂ) (j : ℕ) (x : ℝ) := (1/m)^j • iteratedDeriv j H x
def jetSymbol (m : ℝ) (n : ℤ) (j : ℕ) : ℂ := ((coverFreq m n : ℂ)*Complex.I)^j

theorem coefficient_jet (m : ℝ) (H : ℝ → ℂ) (per : Function.Periodic H period)
    (sm : ContDiff ℝ ∞ H) (j : ℕ) (n : ℤ) :
    coeff (angularJet m H j) n = jetSymbol m n j * coeff H n := by
  unfold angularJet
  rw [coeff_real_smul,coeff_derivative_order per sm]
  simp only [jetSymbol,coverFreq,Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_intCast]
  rw [←mul_assoc,←mul_pow]
  congr 2
  ring

theorem jet_field (m : ℝ) (H : ℝ → ℂ) (per : Function.Periodic H period)
    (sm : ContDiff ℝ ∞ H) (j : ℕ)
    (s : Summable (fun n => ‖jetSymbol m n j * coeff H n‖)) :
    angularJet m H j = field (fun n => jetSymbol m n j * coeff H n) := by
  have c := ((contDiff_infty.mp sm j).continuous_iteratedDeriv j le_rfl).const_smul ((1/m)^j)
  have p : Function.Periodic (angularJet m H j) period := by
    intro x
    simp only [angularJet,iterated_periodic per j x]
  funext x
  have ss : Summable (fun n => ‖coeff (angularJet m H j) n‖) := by simpa only [coefficient_jet m H per sm] using s
  simpa only [coefficient_jet m H per sm,wave,field] using invert_coeff (angularJet m H j) c p ss x

/-- Fourier integration of an actual monomial in the physical angular
derivatives. Both the output frequency weights and the derivative excess are
explicit. This estimate applies to all rows of the numerator and denominator. -/
theorem jet_monomial_estimate (m : ℝ) (H : ℝ → ℂ) (per : Function.Periodic H period)
    (sm : ContDiff ℝ ∞ H) (q d k : ℕ) (j : Fin (k+1) → ℕ) (ord : ∑i,(j i-1) ≤ d)
    (regular : ∀ ℓ, Summable (fun n => weight (coverFreq m n)^ℓ * ‖coeff H n‖)) :
    let C := fun n => coeff (fun x => ∏i,angularJet m H (j i) x) n
    Summable (fun n => weight (coverFreq m n)^q*‖C n‖) ∧
    (∑'n,weight (coverFreq m n)^q*‖C n‖) ≤ ((k+1:ℕ):ℝ)^(q+1) *
      (∑'n,weight (coverFreq m n)^(q+d+1)*‖coeff H n‖) *
      (∑'n,weight (coverFreq m n)*‖coeff H n‖)^k := by
  let B := fun (i : Fin (k+1)) (n : ℤ) => jetSymbol m n (j i)*coeff H n
  have sb (i) : Summable (fun n => ‖B i n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (regular (j i))
    intro n
    simp only [B,jetSymbol,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply pow_le_pow_left₀ (abs_nonneg _)
    unfold weight; linarith
  have same (n : ℤ) : coeff (fun x => ∏i,angularJet m H (j i) x) n = productOutput B n := by
    rw [show (fun x => ∏i,angularJet m H (j i) x)=(fun x => ∏i,field (B i) x) by
      funext x;apply Finset.prod_congr rfl;intro i _;exact congrFun (jet_field m H per sm (j i) (sb i)) x]
    exact coefficient_of_product B sb n
  dsimp only
  simp_rw [same]
  exact angular_product_orders q d m (coeff H) j ord (by simpa using regular 1) (regular _)

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.jet_monomial_estimate
