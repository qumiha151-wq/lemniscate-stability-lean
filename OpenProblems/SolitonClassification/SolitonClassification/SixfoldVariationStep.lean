import SolitonClassification.Reflected.Trace
import SolitonClassification.Rotating.VariationDataCertificate
import SolitonClassification.Rotating.UniversalVariationOrder22

/-! Computable enclosures of the derivative of the actual flow on a Taylor step. -/
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
open Set SolitonClassification.Reflected SolitonClassification.Rotating
open SolitonClassification.Rotating.UniversalMajorant
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def pushColumn (st w : FixedTaylorState) (n : ℕ) : FixedTaylorState :=
  { w with coeffs := w.coeffs.push (fixedVariationNext mesh n st w) }

def columnCoefficients (st : FixedTaylorState) (w : Box) : ℕ → FixedTaylorState
  | 0 => initialFixedTaylorState (boxFn w)
  | n+1 => pushColumn st (columnCoefficients st w n) n

private theorem push_get (st w : FixedTaylorState) (n j : ℕ) (i : Fin 6) :
    (pushColumn st w n).coefficient j i =
      if j=w.coeffs.size then (fixedVariationNext mesh n st w)[i.val] else w.coefficient j i := by
  simp only [FixedTaylorState.coefficient,pushColumn,Array.getElem?_push]
  split_ifs <;> rfl

private theorem coefficients_sound {b w : Box} {a v : State}
    (ha : BoxContains b a) (hv : BoxContains w v) (N n : ℕ) (hn : n≤N) :
    let st := computeFixedTaylor mesh (boxFn b) N
    let wt := columnCoefficients st w n
    wt.coeffs.size=n+1 ∧
      ∀j≤n,∀i,(wt.coefficient j i).Contains mesh (variationCoeff a v j i) := by
  let st := computeFixedTaylor mesh (boxFn b) N
  have hS : 0<mesh := by norm_num [mesh]
  have hs := computeFixedTaylor_sound hS ha N
  change (columnCoefficients st w n).coeffs.size=n+1 ∧ _
  induction n with
  | zero =>
    refine ⟨rfl,?_⟩
    intro j hj i
    have hj0 : j=0 := by omega
    subst j
    simpa [columnCoefficients,FixedTaylorState.coefficient,initialFixedTaylorState,
      variationCoeff_zero,boxFn] using hv i
  | succ n ih =>
    obtain ⟨size,old⟩ := ih (by omega)
    let wt := columnCoefficients st w n
    have next (i : Fin 6) : (fixedVariationNext mesh n st wt)[i.val].Contains mesh
        (variationCoeff a v (n+1) i) := by
      have h := FixedBall.contains_divNat hS (fixedVariationRHS_contains hS st.coefficient
        st.square wt.coefficient (taylorCoeff a) (squareCoeff (taylorCoeff a)) (variationCoeff a v) n
        (fun j hj => hs.coefficients j (by omega)) (fun j hj => hs.squares j (by omega)) old i) (n+1)
      have hr := congrFun (variationCoeff_recurrence a v n) i
      simp only [Pi.smul_apply,smul_eq_mul] at hr
      have eqn : variationRHS (taylorCoeff a) (squareCoeff (taylorCoeff a)) (variationCoeff a v) n i /
          (n+1:ℝ) = variationCoeff a v (n+1) i := by rw [←hr];field_simp
      simpa only [fixedVariationNext,Vector.getElem_ofFn,Nat.cast_add,Nat.cast_one,eqn] using h
    constructor
    · simpa only [columnCoefficients,pushColumn,Array.size_push] using congrArg (·+1) size
    · intro j hj i
      change ((pushColumn st wt n).coefficient j i).Contains mesh _
      rw [push_get,show wt.coeffs.size=n+1 from size]
      by_cases he : j=n+1
      · subst j;simpa using next i
      · simpa [he] using old j (by omega) i

def columnPolynomialOn (th : FixedBall) (b w : Box) : Box :=
  let st := computeFixedTaylor mesh (boxFn b) order
  let wt := columnCoefficients st w order
  Vector.ofFn fun i => fixedHorner mesh th (fun j => wt.coefficient j i) 0 (order+1)

private theorem polynomial_contains {b w : Box} {a v : State} (ha : BoxContains b a)
    (hv : BoxContains w v) {th : FixedBall} {t : ℝ} (ht : th.Contains mesh t) (i : Fin 6) :
    (columnPolynomialOn th b w)[i.val].Contains mesh ((variationPolynomial a v order i).eval t) := by
  have hvv := (coefficients_sound ha hv order order le_rfl).2
  have he : (variationPolynomial a v order i).eval t =
      ∑j∈Finset.range (order+1),variationCoeff a v j i*t^j := by
    simp [variationPolynomial,Polynomial.eval_finsetSum]
  rw [he]
  simpa only [columnPolynomialOn,Vector.getElem_ofFn,Nat.zero_add] using
    fixedHorner_contains (S:=mesh) (by norm_num [mesh]) th t ht
      (fun j => (columnCoefficients (computeFixedTaylor mesh (boxFn b) order) w order).coefficient j i)
      (fun j => variationCoeff a v j i) 0 (order+1)
      (fun j hj => by simpa only [Nat.zero_add] using hvv j (by omega) i)

def columnSmall (w : Box) : Prop :=
  ∀i : Fin 6, |w[i.val].center|+w[i.val].radius ≤ 250*(mesh:ℤ)

instance (w : Box) : Decidable (columnSmall w) := inferInstanceAs (Decidable (∀_ : Fin 6,_))

theorem columnSmall_sound {w : Box} {v : State} (hw : BoxContains w v) (hs : columnSmall w) :
    ‖v‖≤250 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  let z := w[i.val]
  have hp := hw i
  change |v i - (((z.center:ℚ)/mesh:ℚ):ℝ)| ≤ (((z.radius:ℚ)/mesh:ℚ):ℝ) at hp
  have b : |(z.center:ℝ)|+(z.radius:ℝ) ≤ 250*(mesh:ℝ) := by exact_mod_cast hs i
  have ht := abs_sub_le (v i) ((z.center:ℝ)/mesh) 0
  simp only [sub_zero,abs_div] at ht
  push_cast at hp
  rw [Real.norm_eq_abs]
  norm_num [mesh] at hp ht b ⊢
  linarith

def advanceColumnOn (th : FixedBall) (b w : Box) : Box :=
  (columnPolynomialOn th b w).map fun z => {z with radius := z.radius+10^12}

def advanceColumn (h : ℚ) (b w : Box) : Box := advanceColumnOn (FixedBall.ofRat mesh h) b w

theorem advanceColumnOn_sound {a v : State} {b w : Box}
    (ha : BoxContains b a) (hv : BoxContains w v) (tube : a∈innerTube)
    (small : columnSmall w) {th : FixedBall} {t : ℝ} (ht : t∈Icc 0 (universalStepCap:ℝ))
    (timeBall : th.Contains mesh t) :
    BoxContains (advanceColumnOn th b w) (fderiv ℝ (Flow t) a v) := by
  intro i
  have er := universal_signed_trueVariation60_20_error 1 (by norm_num) tube v ht
  have coord := (coordinate_bound _ i).trans (er.trans (mul_le_mul_of_nonneg_right
    (columnSmall_sound hv small) (by norm_num)))
  simp only [one_mul,Pi.sub_apply,polynomialPath] at coord
  have hp := polynomial_contains ha hv timeBall i
  let z := (columnPolynomialOn th b w)[i.val]
  change |(variationPolynomial a v order i).eval t-(((z.center:ℚ)/mesh:ℚ):ℝ)| ≤
      (((z.radius:ℚ)/mesh:ℚ):ℝ) at hp
  change |(fderiv ℝ (Flow t) a v) i-_|≤_
  simp only [advanceColumnOn,boxFn,Vector.getElem_map]
  change |(fderiv ℝ (Flow t) a v) i-(((z.center:ℚ)/mesh:ℚ):ℝ)| ≤
      ((((z.radius+10^12:ℤ):ℚ)/mesh:ℚ):ℝ)
  apply (abs_sub_le _ ((variationPolynomial a v order i).eval t) _).trans
  change |(fderiv ℝ (Flow t) a v) i-(variationPolynomial a v order i).eval t|≤_ at coord
  have add := add_le_add coord hp
  push_cast at add ⊢
  norm_num [mesh] at add ⊢
  linarith

theorem advanceColumn_sound {a v : State} {b w : Box}
    (ha : BoxContains b a) (hv : BoxContains w v) (tube : a∈innerTube)
    (small : columnSmall w) {h : ℚ} (hh : h∈Icc 0 universalStepCap) :
    BoxContains (advanceColumn h b w) (fderiv ℝ (Flow (h:ℝ)) a v) :=
  advanceColumnOn_sound ha hv tube small ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
    (FixedBall.contains_ofRat (by norm_num [mesh]) h)

#print axioms advanceColumnOn_sound
#print axioms advanceColumn_sound
end ClosedSimilarity.AxisReturn.Sixfold.Tape

