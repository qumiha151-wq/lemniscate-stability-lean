import SolitonClassification.AxisPackedColumn

namespace ClosedSimilarity.AxisReturn.PackedDigits
open Set SolitonClassification.Rotating SolitonClassification.Reflected
open SolitonClassification.Rotating.UniversalMajorant
open ClosedSimilarity.AxisReturn.Sixfold.Tape
set_option maxHeartbeats 200000

def Rows.ball (st : Rows) (n : ℕ) (i : Fin 6) : FixedBall :=
  ⟨coeff (st.coord i).c n,coeff (st.coord i).r n⟩

def Rows.initialBox (st : Rows) : Box := Vector.ofFn (st.ball 0)

def Rows.polynomialBox (st : Rows) (N : ℕ) (th : FixedBall) : Box :=
  Vector.ofFn fun i => fixedHorner mesh th (fun j => st.ball j i) 0 (N+1)

def Rows.filledBox (st : Rows) (N pad : ℕ) (th : FixedBall) : Box :=
  (st.polynomialBox N th).map fun z => {z with radius:=z.radius+(pad:ℤ)}

lemma row_contains {st : Rows} {n : ℕ} {i : Fin 6} {x : ℝ} :
    (st.ball n i).Contains mesh x ↔ (st.coord i).Holds n ((mesh:ℝ)*x) := by
  let c := coeff (st.coord i).c n
  let r := coeff (st.coord i).r n
  change |x-(((c:ℚ)/mesh:ℚ):ℝ)| ≤ (((r:ℚ)/mesh:ℚ):ℝ) ↔ |(mesh:ℝ)*x - c| ≤ r
  push_cast
  have hm : (0:ℝ)<mesh := by norm_num [mesh]
  rw [le_div_iff₀ hm, show (mesh:ℝ)*x-c=(x-c/mesh)*mesh by field_simp,
    abs_mul, abs_of_pos hm]

lemma initial_holds {st : Rows} {b : Box} {a : State} (eqn : st.initialBox=b)
    (ha : BoxContains b a) : ∀ i,(st.coord i).Holds 0 ((mesh:ℝ)*a i) := by
  subst b
  intro i
  apply row_contains.mp
  simpa only [Rows.initialBox, boxFn, Vector.getElem_ofFn] using ha i

lemma polynomial_holds {st : Rows} {N : ℕ} {x : ℕ → State} (hs : ∀ j ≤ N, st.Holds mesh x j)
    {th : FixedBall} {t : ℝ} (ht : th.Contains mesh t) (i : Fin 6) :
    (st.polynomialBox N th)[i.val].Contains mesh
      (∑ j ∈ Finset.range (N+1), x j i*t^j) := by
  simpa only [Rows.polynomialBox, Vector.getElem_ofFn, Nat.zero_add] using
    fixedHorner_contains (S:=mesh) (by norm_num [mesh]) th t ht (fun j => st.ball j i)
      (fun j => x j i) 0 (N+1) (fun j hj => by
        rw [Nat.zero_add]
        apply row_contains.mpr
        simpa only [Int.cast_natCast] using hs j (by omega) i)

lemma add_padding {x y : ℝ} {z : FixedBall} {pad : ℕ} (hy : z.Contains mesh y)
    (hx : |x-y|≤(pad:ℝ)/mesh) :
    ({z with radius:=z.radius+(pad:ℤ)} : FixedBall).Contains mesh x := by
  change |y-(((z.center:ℚ)/mesh:ℚ):ℝ)|≤(((z.radius:ℚ)/mesh:ℚ):ℝ) at hy
  change |x-(((z.center:ℚ)/mesh:ℚ):ℝ)|≤((((z.radius+(pad:ℤ):ℤ):ℚ)/mesh:ℚ):ℝ)
  apply (abs_sub_le _ y _).trans
  have h := add_le_add hx hy
  push_cast at h ⊢
  norm_num [mesh] at h ⊢
  linarith

theorem state_endpoint {H A : ℤ} {N pad : ℕ} {ε : ℚ} {st : Rows} {sq : Series}
    {b : Box} {a : State} (ok : stateCheck H A mesh N st sq) (base : st.initialBox=b)
    (e0 : 0≤ε) (e1 : ε≤1) (res : stateResidualAtCap N≤ε)
    (exc : (19/2)*(stateScalarValueAtCap N-1)≤129/250) (budget : 2*ε*universalStepCap≤(pad:ℚ)/mesh)
    (ha : BoxContains b a) (tube : a∈innerTube) {th : FixedBall} {t : ℝ}
    (ht : t∈Icc 0 (universalStepCap:ℝ)) (hball : th.Contains mesh t) :
    BoxContains (st.filledBox N pad th) (Flow t a) := by
  have first : st.Holds mesh (taylorCoeff a) 0 := by
    simpa only [Rows.Holds,taylorCoeff_zero,Int.cast_natCast] using initial_holds (st:=st) base ha
  have hs := (state_coefficients (a:=a) (H:=H) (A:=A) (S:=mesh) (N:=N) (st:=st) (sq:=sq) ok first).1
  have er := universal_signed_trueTaylor_order_error 1 (by norm_num) (N:=N) (ε:=ε) (δ:=(pad:ℚ)/mesh) tube e0 e1 res exc budget ht
  intro i
  have coord := (coordinate_bound _ i).trans er
  simp only [one_mul,Pi.sub_apply,polynomialPath] at coord
  change |Flow t a i-(taylorPolynomial a N i).eval t| ≤ _ at coord
  have hp := polynomial_holds (st:=st) (N:=N) (x:=taylorCoeff a) hs hball i
  have he : (taylorPolynomial a N i).eval t = ∑j∈Finset.range (N+1),taylorCoeff a j i*t^j := by
    simp [taylorPolynomial,Polynomial.eval_finsetSum]
  rw [←he] at hp
  have hb : |Flow t a i-(taylorPolynomial a N i).eval t| ≤ (pad:ℝ)/mesh := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using coord
  simpa only [Rows.filledBox, boxFn, Vector.getElem_map] using add_padding (pad:=pad) hp hb

theorem column_endpoint {H A : ℤ} {st w : Rows} {sq : Series} {a v : State} {b z : Box}
    (ok : stateCheck H A mesh order st sq) (columnOK : columnCheck H A mesh order st sq w)
    (base : st.initialBox=b) (start : w.initialBox=z) (ha : BoxContains b a) (hv : BoxContains z v)
    (tube : a∈innerTube) (small : columnSmall z) {th : FixedBall} {t : ℝ}
    (ht : t∈Icc 0 (universalStepCap:ℝ)) (hball : th.Contains mesh t) :
    BoxContains (w.filledBox order (10^12) th) (fderiv ℝ (Flow t) a v) := by
  have first : st.Holds mesh (taylorCoeff a) 0 := by
    simpa only [Rows.Holds,taylorCoeff_zero,Int.cast_natCast] using initial_holds (st:=st) base ha
  have second : w.Holds mesh (variationCoeff a v) 0 := by
    simpa only [Rows.Holds,variationCoeff_zero,Int.cast_natCast] using initial_holds (st:=w) start hv
  have hs := column_coefficients (a:=a) (v:=v) (H:=H) (A:=A) (S:=mesh) (N:=order)
    (st:=st) (w:=w) (sq:=sq) ok columnOK first second
  have er := universal_signed_trueVariation60_20_error 1 (by norm_num) tube v ht
  intro i
  have coord := (coordinate_bound _ i).trans (er.trans (mul_le_mul_of_nonneg_right
    (columnSmall_sound hv small) (by norm_num)))
  simp only [one_mul,Pi.sub_apply,polynomialPath] at coord
  change |(fderiv ℝ (Flow t) a v) i-(variationPolynomial a v order i).eval t| ≤ _ at coord
  have hp := polynomial_holds (st:=w) (N:=order) (x:=variationCoeff a v) hs hball i
  have he : (variationPolynomial a v order i).eval t =
      ∑j∈Finset.range (order+1),variationCoeff a v j i*t^j := by
    simp [variationPolynomial,Polynomial.eval_finsetSum]
  rw [←he] at hp
  have hb : |(fderiv ℝ (Flow t) a v) i-(variationPolynomial a v order i).eval t| ≤
      ((10^12:ℕ):ℝ)/mesh := coord.trans (by norm_num [mesh])
  simpa only [Rows.filledBox, boxFn, Vector.getElem_map] using add_padding (pad:=10^12) hp hb

#print axioms state_endpoint
#print axioms column_endpoint
end ClosedSimilarity.AxisReturn.PackedDigits
