import LengthGrowth.ActualFlow.RadialJetCoefficients
import LengthGrowth.ActualFlow.RadialWienerAlgebra
import LengthGrowth.ActualFlow.RadialFinitePolynomials

noncomputable section
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.RadialWiener.Coefficients

def jetRow (e : JetTerm) (m : ℝ) (H : ℝ → ℂ) (x : ℝ) :=
  (e.coefficient:ℝ) • (e.orders.map (fun j => angularJet m H j x)).prod
def polynomialField (terms : List JetTerm) (m : ℝ) (H : ℝ → ℂ) (x : ℝ) :=
  (terms.map (fun e => jetRow e m H x)).sum
def rowMajor (b : ℕ) (e : JetTerm) : ℚ :=
  (e.coefficient.natAbs:ℚ) * (e.degree:ℚ)^2 * (1/8:ℚ)^(e.degree-b)

theorem row_continuous (e : JetTerm) (m : ℝ) {H : ℝ → ℂ} (sm : ContDiff ℝ ∞ H) :
    Continuous (jetRow e m H) := by
  have cj (j : ℕ) : Continuous (angularJet m H j) :=
    ((contDiff_infty.mp sm j).continuous_iteratedDeriv j le_rfl).const_smul ((1/m)^j : ℝ)
  have L (l : List ℕ) : Continuous (fun x => (l.map (fun j => angularJet m H j x)).prod) := by
    induction l with
    | nil => simpa using (continuous_const : Continuous (fun _ : ℝ => (1:ℂ)))
    | cons j js ih =>
      simp only [List.map_cons,List.prod_cons]
      exact continuous_mul.comp ((cj j).prodMk ih)
  exact (L e.orders).const_smul (e.coefficient:ℝ)

theorem polynomial_continuous (terms : List JetTerm) (m : ℝ) {H : ℝ → ℂ} (sm : ContDiff ℝ ∞ H) :
    Continuous (polynomialField terms m H) := by
  induction terms with
  | nil => exact continuous_const
  | cons e l ih => exact (row_continuous e m sm).add ih

private theorem list_jet_estimate (m : ℝ) (H : ℝ → ℂ) (per : Function.Periodic H period)
    (sm : ContDiff ℝ ∞ H) (q d i : ℕ) (js : List ℕ)
    (ord : ((i::js).map (fun j => j-1)).sum ≤ d) (regular : ∀ℓ,hasMoment m ℓ H) :
    let F := fun x => ((i::js).map (fun j => angularJet m H j x)).prod
    hasMoment m q F ∧ moment m q F ≤ ((js.length+1:ℕ):ℝ)^(q+1) *
      moment m (q+d+1) H * (moment m 1 H)^js.length := by
  let j : Fin (js.length+1) → ℕ := fun k => (i::js)[k.val]
  have o : ∑k,(j k-1) ≤ d := by
    change ∑ k : Fin (i::js).length, ((i::js)[k.val]-1) ≤ d
    rw [Fin.sum_univ_fun_getElem (i::js) (fun n => n-1)];exact ord
  have z := jet_monomial_estimate m H per sm q d js.length j o regular
  have eqf (x) : (∏k, angularJet m H (j k) x) = ((i::js).map (fun k => angularJet m H k x)).prod :=
    Fin.prod_univ_fun_getElem (i::js) (fun k => angularJet m H k x)
  simpa only [eqf,moment,pow_one,hasMoment] using z

private theorem row_bound (m : ℝ) (H : ℝ → ℂ) (per : Function.Periodic H period)
    (sm : ContDiff ℝ ∞ H) (regular : ∀ℓ,hasMoment m ℓ H)
    (small : moment m 1 H ≤ 1/8) (e : JetTerm) (b q d : ℕ) (bp : 0<b)
    (bdeg : b≤e.degree) (excess : e.excess≤d) (qsmall : q≤1) :
    hasMoment m q (jetRow e m H) ∧ moment m q (jetRow e m H) ≤
      (rowMajor b e:ℝ)*moment m (q+d+1) H*(moment m 1 H)^(b-1) := by
  have mp := moment_nonneg m 1 H
  have hp := moment_nonneg m (q+d+1) H
  cases ords : e.orders with
  | nil =>
    have h := e.orders_length
    rw [ords,List.length_nil] at h
    omega
  | cons i js =>
    have deg : js.length+1=e.degree := by simpa only [ords,List.length_cons] using e.orders_length
    have excess' : ((i::js).map (fun j => j-1)).sum ≤ d := by
      have o := e.orders_excess
      rw [Fin.sum_univ_fun_getElem e.orders (fun n => n-1),ords] at o
      exact o.trans_le excess
    let F := fun x => ((i::js).map (fun j => angularJet m H j x)).prod
    have ⟨ss,h⟩ := list_jet_estimate m H per sm q d i js excess' regular
    have scale := moment_smul m (e.coefficient:ℝ) q F ss
    have jf : jetRow e m H=(fun x => (e.coefficient:ℝ) • F x) := by funext x; simp [jetRow,F,ords]
    rw [jf]
    refine ⟨scale.1,scale.2.trans_le ?_⟩
    have deg1 : (1:ℝ) ≤ (js.length+1:ℕ) := by exact_mod_cast Nat.succ_pos _
    have power := pow_le_pow_right₀ deg1 (show q+1≤2 by omega)
    have split : js.length=e.degree-b+(b-1) := by omega
    have low : (moment m 1 H)^js.length ≤ (1/8:ℝ)^(e.degree-b) * (moment m 1 H)^(b-1) := by
      rw [split,pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ mp small _) (pow_nonneg mp _)
    have h' := mul_le_mul (mul_le_mul_of_nonneg_right power hp) low (pow_nonneg mp _)
      (mul_nonneg (sq_nonneg _) hp)
    have absEq : (e.coefficient.natAbs:ℝ)=|(e.coefficient:ℝ)| := by
      calc
        _ = ((e.coefficient.natAbs:ℤ):ℝ) := by simp
        _ = _ := by rw [Int.natCast_natAbs,Int.cast_abs]
    have res := mul_le_mul_of_nonneg_left (h.trans h') (abs_nonneg (e.coefficient:ℝ))
    refine res.trans_eq ?_
    dsimp only [rowMajor]
    push_cast
    rw [absEq,←deg]
    push_cast
    ring

theorem polynomial_moment_bound (m : ℝ) (H : ℝ → ℂ) (per : Function.Periodic H period)
    (sm : ContDiff ℝ ∞ H) (regular : ∀ℓ,hasMoment m ℓ H)
    (small : moment m 1 H ≤ 1/8) (terms : List JetTerm) (b q d : ℕ) (bp : 0<b)
    (order : ∀ e ∈ terms,b≤e.degree ∧ e.excess≤d) (qsmall : q≤1) :
    hasMoment m q (polynomialField terms m H) ∧ moment m q (polynomialField terms m H) ≤
      (polynomialMajorant b terms:ℝ)*moment m (q+d+1) H*(moment m 1 H)^(b-1) := by
  induction terms with
  | nil =>
    have z := moment_zero m q
    refine ⟨z.1,?_⟩
    change moment m q (fun _ => 0) ≤ _
    rw [z.2]
    simp [polynomialMajorant]
  | cons e l ih =>
    have er := order e (List.mem_cons_self ..)
    obtain ⟨es,eb⟩ := row_bound m H per sm regular small e b q d bp er.1 er.2 qsmall
    obtain ⟨ls,lb⟩ := ih (fun e he => order e (List.mem_cons_of_mem _ he))
    obtain ⟨ss,plus⟩ := moment_add m q (row_continuous e m sm) (polynomial_continuous l m sm) es ls
    refine ⟨ss,plus.trans ((add_le_add eb lb).trans_eq ?_)⟩
    have e : polynomialMajorant b (e::l)=rowMajor b e + polynomialMajorant b l := rfl
    rw [e,Rat.cast_add]
    ring

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.polynomial_moment_bound
