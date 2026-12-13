import LengthGrowth.ActualFlow.OdeTraceJac
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Smooth dependence on the initial coordinate for a time-dependent
one-dimensional ODE. The field itself needs only continuity in time,
jointly with each spatial derivative. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 650000

def OdeSpace : ℕ → (ℝ → ℝ → ℝ) → Prop
  | 0, f => Continuous (Function.uncurry f)
  | n+1, f => Continuous (Function.uncurry f) ∧ ∃ g : ℝ → ℝ → ℝ,
      (∀ t x, HasDerivAt (f t) (g t x) x) ∧ OdeSpace n g

variable {f g V Z : ℝ → ℝ → ℝ} {n : ℕ}

theorem OdeSpace.base (h : OdeSpace n f) : Continuous (Function.uncurry f) := by
  cases n with
  | zero => exact h
  | succ _ => exact h.1

theorem OdeSpace.step (h : OdeSpace (n+1) f) :
    ∃ g : ℝ → ℝ → ℝ, (∀ t x, HasDerivAt (f t) (g t x) x) ∧ OdeSpace n g := h.2

theorem OdeSpace.of_step (h : Continuous (Function.uncurry f))
    (hd : ∀ t x, HasDerivAt (f t) (g t x) x) (hg : OdeSpace n g) : OdeSpace (n+1) f :=
  ⟨h,g,hd,hg⟩

theorem OdeSpace.down (h : OdeSpace (n+1) f) : OdeSpace n f := by
  induction n generalizing f with
  | zero => exact h.base
  | succ n ih =>
    obtain ⟨g,hd,hg⟩ := h.step
    exact OdeSpace.of_step h.base hd (ih hg)

theorem OdeSpace.add (h : OdeSpace n f) (k : OdeSpace n g) :
    OdeSpace n (fun t x => f t x + g t x) := by
  induction n generalizing f g with
  | zero => exact h.base.add k.base
  | succ n ih =>
    obtain ⟨u,du,hu⟩ := h.step
    obtain ⟨v,dv,hv⟩ := k.step
    exact OdeSpace.of_step (h.base.add k.base) (fun t x => (du t x).add (dv t x)) (ih hu hv)

theorem OdeSpace.mul (h : OdeSpace n f) (k : OdeSpace n g) :
    OdeSpace n (fun t x => f t x * g t x) := by
  induction n generalizing f g with
  | zero => exact h.base.mul k.base
  | succ n ih =>
    obtain ⟨u,du,hu⟩ := h.step
    obtain ⟨v,dv,hv⟩ := k.step
    exact OdeSpace.of_step (h.base.mul k.base) (fun t x => (du t x).mul (dv t x))
      ((ih hu k.down).add (ih h.down hv))

theorem OdeSpace.exp (h : OdeSpace n f) : OdeSpace n (fun t x => Real.exp (f t x)) := by
  induction n with
  | zero => exact h.base.rexp
  | succ n ih =>
    obtain ⟨u,du,hu⟩ := h.step
    exact OdeSpace.of_step h.base.rexp (fun t x => (du t x).exp) ((ih h.down).mul hu)

theorem OdeSpace.comp (h : OdeSpace n f) (k : OdeSpace n g) :
    OdeSpace n (fun t x => f t (g t x)) := by
  have hc : Continuous (Function.uncurry (fun t x => f t (g t x))) :=
    h.base.comp (continuous_fst.prodMk k.base)
  induction n generalizing f g with
  | zero => exact hc
  | succ n ih =>
    obtain ⟨u,du,hu⟩ := h.step
    obtain ⟨v,dv,hv⟩ := k.step
    have hh : OdeSpace n (fun t x => u t (g t x)) :=
      ih hu k.down (hu.base.comp (continuous_fst.prodMk k.base))
    exact OdeSpace.of_step hc (fun t x => (du t (g t x)).comp x (dv t x)) (hh.mul hv)

private theorem odeTimeIntegral (h : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry (fun t x => ∫ r in (0:ℝ)..t, f r x)) := by
  have hd : Continuous (Function.uncurry (fun x r => f r x)) :=
    h.comp (continuous_snd.prodMk continuous_fst)
  have hi : Continuous (fun p : ℝ × ℝ => ∫ r in (0:ℝ)..p.2, f r p.1) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous hd
  exact hi.comp (continuous_snd.prodMk continuous_fst)

theorem OdeSpace.integral (h : OdeSpace n f) :
    OdeSpace n (fun t x => ∫ r in (0:ℝ)..t, f r x) := by
  induction n generalizing f with
  | zero => exact odeTimeIntegral h.base
  | succ n ih =>
    obtain ⟨u,du,hu⟩ := h.step
    exact OdeSpace.of_step (odeTimeIntegral h.base) (ode_initial_integral h.base hu.base du) (ih hu)

theorem OdeSpace.deriv (h : OdeSpace (n+1) f) : OdeSpace n (fun t => _root_.deriv (f t)) := by
  obtain ⟨u,du,hu⟩ := h.step
  rw [show (fun t => _root_.deriv (f t)) = u from funext fun t => funext fun x => (du t x).deriv]
  exact hu

theorem OdeSpace.jet (h : OdeSpace (n+1) f) :
    OdeSpace 1 (fun t => iteratedDeriv n (f t)) := by
  induction n generalizing f with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ n ih =>
    simp_rw [iteratedDeriv_succ']
    exact ih h.deriv

theorem odeSpace_of_rows {F : ℕ → ℝ → ℝ → ℝ}
    (hc : ∀ i, Continuous (Function.uncurry (F i)))
    (hd : ∀ i t x, HasDerivAt (F i t) (F (i+1) t x) x) (n i : ℕ) : OdeSpace n (F i) := by
  induction n generalizing i with
  | zero => exact hc i
  | succ n ih => exact OdeSpace.of_step (hc i) (hd i) (ih (i+1))

theorem OdeTrace.space (h : OdeTrace V Z) (hv : ∀ n, OdeSpace n V) (n : ℕ) :
    OdeSpace n Z := by
  induction n with
  | zero => exact h.cont
  | succ n ih =>
    obtain ⟨u,du,hu⟩ := (hv (n+1)).step
    exact OdeSpace.of_step h.cont (h.jacobian hu.base du) (hu.comp ih).integral.exp

theorem OdeTrace.jet_cont (h : OdeTrace V Z) (hv : ∀ n, OdeSpace n V) (n : ℕ) :
    Continuous (Function.uncurry (fun t => iteratedDeriv n (Z t))) :=
  (h.space hv (n+1)).jet.base

theorem OdeTrace.smooth (h : OdeTrace V Z) (hv : ∀ n, OdeSpace n V) (t : ℝ) :
    ContDiff ℝ ∞ (Z t) := by
  apply contDiff_of_differentiable_iteratedDeriv (n := (⊤ : ℕ∞))
  intro n _
  obtain ⟨u,du,_⟩ := (h.space hv (n+1)).jet.step
  exact fun x => (du t x).differentiableAt

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.odeSpace_of_rows
#print axioms LengthGrowth.RotatingFront.Rows.Join.OdeTrace.space
#print axioms LengthGrowth.RotatingFront.Rows.Join.OdeTrace.jet_cont
#print axioms LengthGrowth.RotatingFront.Rows.Join.OdeTrace.smooth

