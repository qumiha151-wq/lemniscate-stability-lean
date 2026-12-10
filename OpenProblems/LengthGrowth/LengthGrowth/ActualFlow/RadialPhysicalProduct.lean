import LengthGrowth.ActualFlow.RadialSeriesCoefficient
import LengthGrowth.ActualFlow.RadialGroupedProduct

noncomputable section
open Finset
namespace LengthGrowth.RadialWiener.Coefficients

private theorem product_norm_summable (k : ℕ) (b : Fin k → ℤ → ℂ)
    (sb : ∀ i,Summable (fun n => ‖b i n‖)) :
    Summable (fun f : Fin k → ℤ => ‖∏i,b i (f i)‖) := by
  classical
  induction k with
  | zero =>
    let _ : Finite (Fin 0 → ℤ) := Finite.of_subsingleton
    let _ : Fintype (Fin 0 → ℤ) := Fintype.ofFinite _
    exact (hasSum_fintype _).summable
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => ℤ)
    apply e.summable_iff.mp
    have tail := ih (fun i => b i.succ) (fun i => sb i.succ)
    have prod := (sb 0).mul_of_nonneg tail (fun i => norm_nonneg _) (fun f => norm_nonneg _)
    simpa only [e,Function.comp_def,Fin.prod_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,
      Fin.cons_succ,norm_mul] using prod

private theorem finite_complex_product (k : ℕ) (b : Fin k → ℤ → ℂ)
    (sb : ∀ i,Summable (fun n => ‖b i n‖)) :
    (∑' f : Fin k → ℤ,∏i,b i (f i))=∏i,∑'n,b i n := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => ℤ)
    rw [←e.tsum_eq (fun f => ∏i,b i (f i)),Fin.prod_univ_succ]
    simp only [e,Fin.prod_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    let B := fun f : Fin k → ℤ => ∏i,b i.succ (f i)
    have ss : Summable (fun f => ‖B f‖) := product_norm_summable _ _ (fun i => sb i.succ)
    rw [← tsum_mul_tsum_of_summable_norm (sb 0) ss,ih (fun i => b i.succ) (fun i => sb i.succ)]

private theorem wave_fin_sum (k : ℕ) (f : Fin k → ℤ) (x : ℝ) :
    wave (∑i,f i) x=∏i,wave (f i) x := by
  induction k with
  | zero => simp [wave,radialWave,axis]
  | succ k ih =>
    rw [Fin.sum_univ_succ,Fin.prod_univ_succ,wave_add,ih]

def productOutput {k : ℕ} (b : Fin k → ℤ → ℂ) := groupedCoefficient
  (fun f : Fin k → ℤ => ∑i,f i) (fun f => ∏i,b i (f i))

/-- The Fourier integral of an actual pointwise product equals the grouped
complex convolution of all input frequencies, on the whole angular circle. -/
theorem coefficient_of_product {k : ℕ} (b : Fin k → ℤ → ℂ)
    (sb : ∀ i,Summable (fun n => ‖b i n‖)) (n : ℤ) :
    coeff (fun x => ∏i,field (b i) x) n = productOutput b n := by
  let idx := fun f : Fin k → ℤ => ∑i,f i
  let c := fun f : Fin k → ℤ => ∏i,b i (f i)
  have sc : Summable (fun f => ‖c f‖) := product_norm_summable k b sb
  have group := grouped_weighted_bound idx (fun _ => (1:ℝ)) (fun _ => le_rfl) c (by simpa using sc)
  have sg : Summable (fun i => ‖productOutput b i‖) := by simpa [productOutput,idx,c] using group.1
  have matchField (x : ℝ) : (∏i,field (b i) x) = field (productOutput b) x := by
    let g := fun f : Fin k → ℤ => c f*wave (idx f) x
    have norms : Summable (fun f => ‖g f‖) := by simpa only [g,norm_mul,norm_wave,mul_one] using sc
    let e := Equiv.sigmaFiberEquiv idx
    have byGroup : HasSum (fun m => ∑'f : {f // idx f=m},g f.val) (∑'f,g f) :=
      (e.hasSum_iff.mpr norms.of_norm.hasSum).sigma (fun m => (norms.of_norm.subtype _).hasSum)
    have equal (m : ℤ) : (∑'f : {f // idx f=m},g f.val) = productOutput b m*wave m x := by
      change (∑'f : {f // idx f=m},g f.val) = (∑'f : {f // idx f=m},c f.val)*wave m x
      rw [←tsum_mul_right];apply tsum_congr;intro f
      dsimp only [g]
      rw [f.property]
    simp_rw [equal] at byGroup
    rw [show field (productOutput b) x=(∑'f,g f) from byGroup.tsum_eq]
    let B := fun (i : Fin k) (j : ℤ) => b i j*wave j x
    have sB (i) : Summable (fun n => ‖B i n‖) := by simpa only [B,norm_mul,norm_wave,mul_one] using sb i
    rw [show (∏i,field (b i) x)=(∑'f : Fin k → ℤ,∏i,B i (f i)) from (finite_complex_product k B sB).symm]
    apply tsum_congr; intro f
    simp only [B,g,c,idx,Finset.prod_mul_distrib,wave_fin_sum]
  rw [funext matchField,coeff_field sg]

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.coefficient_of_product
