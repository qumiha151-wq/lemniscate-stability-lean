import SolitonClassification.IndependentRowsFit
import SolitonClassification.EightJetIdentification

noncomputable section
open scoped ContDiff
namespace ClosedSimilarity.IntrinsicRecognition
open JetSampling
set_option maxHeartbeats 1000000

theorem square_derivs {k : ℝ→ℝ} (hk : ContDiff ℝ ∞ k) (s : ℝ) {n : ℕ} (hn : n≤6) :
    iteratedDeriv n (fun x=>k x^2) s=squareRow (fun j=>iteratedDeriv j k s) n := by
  have cap : (n:ℕ∞ω)≤∞ := WithTop.coe_le_coe.mpr le_top
  have formula:=iteratedDeriv_mul (n:=n) (x:=s) ((hk.of_le cap).contDiffAt) ((hk.of_le cap).contDiffAt)
  change iteratedDeriv n (fun x=>k x^2) s=_
  simp only [sq]
  change iteratedDeriv n (k*k) s=_
  rw [formula]
  interval_cases n <;>
    norm_num [squareRow,Finset.sum_range_succ,Nat.choose] <;> ring

/-- At every marked point of every nonconstant physical profile with positive
dilation two rows of orders at most six recover both infinitesimal rates. -/
theorem physical_row_rank {a b L : ℝ} (u : PeriodicSupportProfile a b L)
    (hk : ContDiff ℝ ∞ u.k) (pos : 0<a) (non : ∃s t,u.k s≠u.k t) (s : ℝ) :
    ∃ i≤6,∃ j≤6,rowMinor (fun x=>u.k x^2) (deriv u.k) i j s≠0 := by
  let z:=sample u s
  have kernel (A B : ℝ) (orth : ∀n≤6,A*squareRow z n+B*z (n+1)=0) : A=0 ∧ B=0 := by
    have actual:=actual_compatible u s
    have altered : compatible z (a+A) (b+B) := by
      constructor
      · intro i small
        have h : loadRow z i=a*squareRow z i+b*z (i+1) := actual.1 i small
        linear_combination h - orth i (by omega)
      · intro zero one
        have h : loadRow z 6=a*squareRow z 6+b*z 7 := actual.2 zero one
        linear_combination h - orth 6 (by decide)
    obtain ⟨aa,bb⟩:=unique_compatible u pos non s altered
    constructor <;> linarith
  have det (i j : ℕ) (h₁ : i≤6) (h₂ : j≤6) :
      rowMinor (fun x=>u.k x^2) (deriv u.k) i j s=
      squareRow z i*z (j+1)-squareRow z j*z (i+1) := by
    unfold rowMinor
    rw [square_derivs hk s h₁,square_derivs hk s h₂]
    simp only [z,sample,iteratedDeriv_succ']
    rfl
  by_contra! all
  by_cases someNon : ∃j≤6,z (j+1)≠0
  · obtain ⟨j,hj,jn⟩:=someNon
    have v:=kernel (z (j+1)) (-squareRow z j) (by
      intro i hi
      have y:=all i hi j hj
      rw [det i j hi hj] at y
      linear_combination y)
    exact jn v.1
  · push Not at someNon
    have v:=kernel 0 1 (fun i hi=>by simp only [zero_mul,one_mul,zero_add,someNon i hi])
    norm_num at v

#print axioms physical_row_rank
end ClosedSimilarity.IntrinsicRecognition
