import SolitonClassification.Reflected.Trace

/-! A real terminal-time interval and a high-precision state step for long shooting arcs. -/
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape
open Set SolitonClassification.Rotating SolitonClassification.Reflected
open SolitonClassification.Rotating.UniversalMajorant
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def statePolyOn (N : ℕ) (th : FixedBall) (b : Box) : Box :=
  let st := computeFixedTaylor mesh (boxFn b) N
  Vector.ofFn fun i => fixedHorner mesh th (fun j => st.coefficient j i) 0 (N+1)

def stateStepOn (N pad : ℕ) (th : FixedBall) (b : Box) : Box :=
  (statePolyOn N th b).map fun z => {z with radius := z.radius+pad}

theorem stateStepOn_sound {N pad : ℕ} {ε : ℚ} (e0 : 0≤ε) (e1 : ε≤1)
    (res : stateResidualAtCap N≤ε) (exc : (19/2)*(stateScalarValueAtCap N-1)≤129/250)
    (budget : 2*ε*universalStepCap≤(pad:ℚ)/mesh) {a : State} {b : Box}
    (ha : BoxContains b a) (tube : a∈innerTube) {th : FixedBall} {t : ℝ}
    (ht : t∈Icc 0 (universalStepCap:ℝ)) (ball : th.Contains mesh t) :
    BoxContains (stateStepOn N pad th b) (Flow t a) := by
  have er := universal_signed_trueTaylor_order_error 1 (by norm_num) tube e0 e1 res exc budget ht
  have st := computeFixedTaylor_sound (by norm_num [mesh] : 0<mesh) ha N
  intro i
  have coord := (coordinate_bound _ i).trans er
  simp only [one_mul,Pi.sub_apply,polynomialPath] at coord
  have he : (taylorPolynomial a N i).eval t =
      ∑j∈Finset.range (N+1),taylorCoeff a j i*t^j := by simp [taylorPolynomial,Polynomial.eval_finsetSum]
  have hp := fixedHorner_contains (S:=mesh) (by norm_num [mesh]) th t ball
      (fun j => (computeFixedTaylor mesh (boxFn b) N).coefficient j i)
      (fun j => taylorCoeff a j i) 0 (N+1)
      (fun j hj => by simpa only [Nat.zero_add] using st.coefficients j (by omega) i)
  simp only [Nat.zero_add,←he] at hp
  let z := (statePolyOn N th b)[i.val]
  have hz : z.Contains mesh ((taylorPolynomial a N i).eval t) := by
    simpa only [z,statePolyOn,Vector.getElem_ofFn] using hp
  change |(taylorPolynomial a N i).eval t-(((z.center:ℚ)/mesh:ℚ):ℝ)|≤
    (((z.radius:ℚ)/mesh:ℚ):ℝ) at hz
  change |Flow t a i-_|≤_
  simp only [stateStepOn,boxFn,Vector.getElem_map]
  change |Flow t a i-(((z.center:ℚ)/mesh:ℚ):ℝ)|≤
    ((((z.radius+(pad:ℤ):ℤ):ℚ)/mesh:ℚ):ℝ)
  apply (abs_sub_le _ ((taylorPolynomial a N i).eval t) _).trans
  have add := add_le_add coord hz
  push_cast at add ⊢
  norm_num [mesh] at add ⊢
  linarith

theorem center26_budget :
    stateResidualAtCap 26≤6/10^24 ∧ (19/2)*(stateScalarValueAtCap 26-1)≤129/250 := by
  decide +kernel

theorem center26_sound {a : State} {b : Box} (ha : BoxContains b a) (tube : a∈innerTube)
    {h : ℚ} (hh : h∈Icc 0 universalStepCap) :
    BoxContains (stateStepOn 26 1000 (FixedBall.ofRat mesh h) b) (Flow h a) :=
  stateStepOn_sound (ε:=6/10^24) (by norm_num) (by norm_num) center26_budget.1 center26_budget.2
    (by norm_num [mesh,universalStepCap]) ha tube
    ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩ (FixedBall.contains_ofRat (by norm_num [mesh]) h)

#print axioms stateStepOn_sound
#print axioms center26_sound
end ClosedSimilarity.AxisReturn.Sixfold.Tape

