import LengthGrowth.ActualFlow.BernoulliQuartic
import LengthGrowth.ActualFlow.BernoulliCubic

/-! The normalized curvature test around the Bernoulli profile. -/
noncomputable section
open MeasureTheory
open LengthGrowth.BernoulliQuartic
namespace LengthGrowth.Bernoulli
set_option maxHeartbeats 850000

def lin (u K P : ℝ) : ℝ := (u+K*P)*(5/18*K^3)
def quad (R h u K P : ℝ) : ℝ :=
  u^2+u*(3/2*K^2*h+K*P)+16/9*K^3*P*h+5/18*K^4*H R h
def cubic (R h u K P : ℝ) : ℝ :=
  u*(2*K*h^2 + h*P - K*R^2/2) + 8/9*K^3*(h^3-R^2*h)+3*K^2*P*h^2

def density (R h u K P : ℝ) : ℝ :=
  (u+(K+h)*(P+H R h))*(u-2/9*K^3+(K+h)^3/2)

theorem expansion (R h u K P : ℝ) :
    density R h u K P =
      (lin u K P + quad R h u K P + cubic R h u K P) +
      (term4 R h u K P + term5 R h K P + term6 R h) := by
  unfold density lin quad cubic term4 term5 term6 H
  ring

/-- Integration of the periodic flux h' F₀ − P V₀. The two derivative
identities for the reference express its stationarity in this gauge. -/
theorem linear_vanishes {hd hdd K P V : ℝ → ℝ} {m c : ℝ}
    (cc : Continuous hdd) (ck : Continuous K)
    (dh : ∀ x, HasDerivAt hd (hdd x) x)
    (dp : ∀ x, HasDerivAt P (K x*hd x-m) x)
    (df : ∀ x, HasDerivAt (fun y => 5/18*K y^3) (V x*K x) x)
    (dv : ∀ x, HasDerivAt V (c-K x*(5/18*K x^3)) x)
    (ph : hd (2*Real.pi)=hd 0) (pk : K (2*Real.pi)=K 0)
    (pp : P (2*Real.pi)=P 0) (pv : V (2*Real.pi)=V 0)
    (mp : mean P=0) (mv : mean V=0) :
    mean (fun x => lin (hdd x) (K x) (P x)) = 0 := by
  have cp := continuous_iff_continuousAt.mpr fun x => (dp x).continuousAt
  have cv := continuous_iff_continuousAt.mpr fun x => (dv x).continuousAt
  let f := fun x => lin (hdd x) (K x) (P x)
  let a := fun x => m * V x
  let b := fun x => (-c) * P x
  have cf : Continuous f := by unfold f lin; fun_prop
  have ca : Continuous a := by unfold a; fun_prop
  have cb : Continuous b := by unfold b; fun_prop
  have dr (x : ℝ) : HasDerivAt
      (fun y => hd y*(5/18*K y^3)-P y*V y) (f x+a x+b x) x := by
    convert ((dh x).mul (df x)).sub ((dp x).mul (dv x)) using 1 <;>
      first | rfl | (dsimp [f, a, b, lin]; ring)
  have z : mean (fun x => f x + a x + b x) = 0 := by
    unfold mean
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dr x)
      (((cf.add ca).add cb).intervalIntegrable 0 (2*Real.pi)), ph, pk, pp, pv,
      sub_self, zero_div]
  change mean (f+a+b)=0 at z
  rw [mean_add (cf.add ca) cb, mean_add cf ca] at z
  dsimp only [a,b] at z
  rw [mean_const_mul, mean_const_mul, mv, mp, mul_zero, mul_zero, add_zero, add_zero] at z
  exact z

/-- The closure and spectral estimates are kept separate from the
polynomial expansion and periodic integration by parts. -/
theorem test_lower {R W : ℝ} {h hd hdd K P : ℝ → ℝ}
    (hr : 0 ≤ R) (hr3 : R ≤ 0.325) (hw : 15*R^2 ≤ W)
    (dh : ∀ x, HasDerivAt h (hd x) x) (ddh : ∀ x, HasDerivAt hd (hdd x) x)
    (cc : Continuous hdd) (ck : Continuous K) (cp : Continuous P)
    (ph : h (2*Real.pi) = h 0) (pd : hd (2*Real.pi) = hd 0)
    (mass : mean (fun x => h x ^ 2) = R^2)
    (kb : ∀ x, |K x| ≤ 2.51) (pb : ∀ x, |K x * h x - P x| ≤ 3.80*R)
    (conv : 3/4 * mean (fun x => (2*h x*hd x)^2) ≤ 1.522 * W * R^2)
    (zero : mean (fun x => lin (hdd x) (K x) (P x)) = 0)
    (q : W ≤ mean (fun x => quad R (h x) (hdd x) (K x) (P x)))
    (r : |mean (fun x => cubic R (h x) (hdd x) (K x) (P x))| ≤ 2.1*R*W) :
    W/20 ≤ mean (fun x => density R (h x) (hdd x) (K x) (P x)) := by
  have ch := continuous_iff_continuousAt.mpr fun x => (dh x).continuousAt
  have c1 : Continuous (fun x => lin (hdd x) (K x) (P x)) := by unfold lin; fun_prop
  have c2 : Continuous (fun x => quad R (h x) (hdd x) (K x) (P x)) := by
    unfold quad H; fun_prop
  have c3 : Continuous (fun x => cubic R (h x) (hdd x) (K x) (P x)) := by
    unfold cubic; fun_prop
  have c4 : Continuous (fun x => term4 R (h x) (hdd x) (K x) (P x)) := by
    unfold term4 H; fun_prop
  have c5 : Continuous (fun x => term5 R (h x) (K x) (P x)) := by
    unfold term5 H; fun_prop
  have c6 : Continuous (fun x => term6 R (h x)) := by unfold term6 H; fun_prop
  simp only [expansion]
  change W/20 ≤ mean (((fun x => lin (hdd x) (K x) (P x)) +
      (fun x => quad R (h x) (hdd x) (K x) (P x)) +
      (fun x => cubic R (h x) (hdd x) (K x) (P x))) +
    ((fun x => term4 R (h x) (hdd x) (K x) (P x)) +
      (fun x => term5 R (h x) (K x) (P x)) + (fun x => term6 R (h x))))
  rw [mean_add ((c1.add c2).add c3) ((c4.add c5).add c6),
      mean_add (c1.add c2) c3, mean_add c1 c2, zero,
      mean_add (c4.add c5) c6, mean_add c4 c5]
  have tail := quartic_bound hr hr3 hw dh ddh cc ck cp ph pd mass kb pb conv
  unfold Q4 Q5 Q6 at tail
  have nn := le_trans (show 0 ≤ 15*R^2 by positivity) hw
  linarith only [tail, (abs_le.mp r).1, q, nn, mul_le_mul_of_nonneg_right hr3 nn]

end LengthGrowth.Bernoulli
#print axioms LengthGrowth.Bernoulli.linear_vanishes
#print axioms LengthGrowth.Bernoulli.test_lower
