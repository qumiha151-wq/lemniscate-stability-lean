import LengthGrowth.ActualFlow.OdeTraceSmooth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Algebra of scalar fields with all spatial derivatives jointly
continuous on the entire plane. Time substitution needs only continuity. -/

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Join

def AllSpace (f : ℝ → ℝ → ℝ) : Prop := ∀ n, OdeSpace n f

namespace AllSpace
variable {f g : ℝ → ℝ → ℝ}

theorem cont (h : AllSpace f) : Continuous (Function.uncurry f) := (h 0).base

theorem jet_cont (h : AllSpace f) (n : ℕ) :
    Continuous (Function.uncurry (fun t => iteratedDeriv n (f t))) :=
  (h (n+1)).jet.base

theorem smooth (h : AllSpace f) (t : ℝ) : ContDiff ℝ ∞ (f t) := by
  apply contDiff_of_differentiable_iteratedDeriv (n := (⊤ : ℕ∞))
  intro n _
  obtain ⟨u,du,_⟩ := (h (n+1)).jet.step
  exact fun x => (du t x).differentiableAt

theorem of_jet (hs : ∀ t, ContDiff ℝ ∞ (f t))
    (hc : ∀ n, Continuous (Function.uncurry (fun t => iteratedDeriv n (f t)))) :
    AllSpace f := by
  let F := fun n t => iteratedDeriv n (f t)
  have hd (i : ℕ) (t x : ℝ) : HasDerivAt (F i t) (F (i+1) t x) x := by
    unfold F
    rw [iteratedDeriv_succ]
    exact ((contDiff_infty.mp (hs t) (i+1)).differentiable_iteratedDeriv i
      (by exact_mod_cast Nat.lt_succ_self i) x).hasDerivAt
  intro n
  simpa only [F,iteratedDeriv_zero] using odeSpace_of_rows (F := F) hc hd n 0

theorem static {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) : AllSpace (fun _ z => v z) := by
  apply of_jet (fun _ => hv)
  intro n
  exact ((contDiff_infty.mp hv n).continuous_iteratedDeriv' n).comp continuous_snd

theorem scalar (c : ℝ → ℝ) (hc : Continuous c) : AllSpace (fun t _ => c t) := by
  intro n
  induction n generalizing c with
  | zero => exact hc.comp continuous_fst
  | succ n ih =>
    exact OdeSpace.of_step (hc.comp continuous_fst) (fun t x => hasDerivAt_const x (c t))
      (ih (fun _ => 0) continuous_const)

theorem const (c : ℝ) : AllSpace (fun _ _ => c) := scalar _ continuous_const

theorem add (h : AllSpace f) (k : AllSpace g) : AllSpace (fun t z => f t z + g t z) :=
  fun n => (h n).add (k n)

theorem mul (h : AllSpace f) (k : AllSpace g) : AllSpace (fun t z => f t z * g t z) :=
  fun n => (h n).mul (k n)

theorem const_mul (h : AllSpace f) (c : ℝ) : AllSpace (fun t z => c * f t z) :=
  (const c).mul h

theorem neg (h : AllSpace f) : AllSpace (fun t z => -f t z) := by
  simpa only [neg_one_mul] using h.const_mul (-1)

theorem sub (h : AllSpace f) (k : AllSpace g) : AllSpace (fun t z => f t z - g t z) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem pow (h : AllSpace f) (m : ℕ) : AllSpace (fun t z => (f t z)^m) := by
  induction m with
  | zero => simpa only [pow_zero] using const 1
  | succ m ih => simpa only [pow_succ] using ih.mul h

theorem deriv (h : AllSpace f) : AllSpace (fun t z => _root_.deriv (f t) z) :=
  fun n => (h (n+1)).deriv

theorem comp (h : AllSpace f) (k : AllSpace g) : AllSpace (fun t z => f t (g t z)) :=
  fun n => (h n).comp (k n)

theorem sin (h : AllSpace f) : AllSpace (fun t z => Real.sin (f t z)) :=
  (static Real.contDiff_sin).comp h

theorem cos (h : AllSpace f) : AllSpace (fun t z => Real.cos (f t z)) :=
  (static Real.contDiff_cos).comp h

theorem exp (h : AllSpace f) : AllSpace (fun t z => Real.exp (f t z)) :=
  fun n => (h n).exp

theorem integral (h : AllSpace f) : AllSpace (fun t x => ∫ r in (0:ℝ)..t, f r x) :=
  fun n => (h n).integral

theorem retime (h : AllSpace f) {r : ℝ → ℝ} (hr : Continuous r) :
    AllSpace (fun t z => f (r t) z) := by
  apply of_jet (fun t => h.smooth (r t))
  intro n
  exact (h.jet_cont n).comp ((hr.comp continuous_fst).prodMk continuous_snd)

end AllSpace
end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.AllSpace.cont
#print axioms LengthGrowth.RotatingFront.Rows.Join.AllSpace.jet_cont
#print axioms LengthGrowth.RotatingFront.Rows.Join.AllSpace.smooth
#print axioms LengthGrowth.RotatingFront.Rows.Join.AllSpace.of_jet
#print axioms LengthGrowth.RotatingFront.Rows.Join.AllSpace.static
#print axioms LengthGrowth.RotatingFront.Rows.Join.AllSpace.scalar
#print axioms LengthGrowth.RotatingFront.Rows.Join.AllSpace.const
#print axioms LengthGrowth.RotatingFront.Rows.Join.AllSpace.add
#print axioms LengthGrowth.RotatingFront.Rows.Join.AllSpace.mul
#print axioms LengthGrowth.RotatingFront.Rows.Join.AllSpace.neg
#print axioms LengthGrowth.RotatingFront.Rows.Join.AllSpace.sub
#print axioms LengthGrowth.RotatingFront.Rows.Join.AllSpace.const_mul
#print axioms LengthGrowth.RotatingFront.Rows.Join.AllSpace.pow
#print axioms LengthGrowth.RotatingFront.Rows.Join.AllSpace.deriv
#print axioms LengthGrowth.RotatingFront.Rows.Join.AllSpace.comp
#print axioms LengthGrowth.RotatingFront.Rows.Join.AllSpace.sin
#print axioms LengthGrowth.RotatingFront.Rows.Join.AllSpace.cos
#print axioms LengthGrowth.RotatingFront.Rows.Join.AllSpace.exp
#print axioms LengthGrowth.RotatingFront.Rows.Join.AllSpace.integral
#print axioms LengthGrowth.RotatingFront.Rows.Join.AllSpace.retime
