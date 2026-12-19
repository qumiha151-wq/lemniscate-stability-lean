import BernoulliFlow.RapidLimit

/-! # Comparison with a bounded moving reference -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

namespace BernoulliFlow


namespace Evolution

open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning OneTurnFlow
open Contraction Entry

open Smoothing (slice slice_eq Family)
variable {c : ForwardImmersion} {s t : ℝ}

structure Compare (c : ForwardImmersion) (f g : Field) : Prop where
  err : Rapid c (fun t x => f t x-g t x)
  ref : Bounded g

namespace Compare
variable {f g p q : Field}

theorem left (a : Compare c f g) : Bounded f := by
  simpa only [sub_add_cancel] using a.err.bounded.add a.ref

theorem fixed (c : ForwardImmersion) (b : ℝ) : Compare c (fun _ _ => b) (fun _ _ => b) := by
  refine ⟨?_,|b|+1,by positivity,Eventually.of_forall (fun _ _ => by linarith)⟩
  simp only [sub_self];exact Rapid.zero c

theorem add (a : Compare c f g) (b : Compare c p q) :
    Compare c (fun t x => f t x+p t x) (fun t x => g t x+q t x) := by
  refine ⟨?_,a.ref.add b.ref⟩
  convert a.err.add b.err using 1
  funext t x;ring

theorem neg (a : Compare c f g) :
    Compare c (fun t x => -f t x) (fun t x => -g t x) := by
  refine ⟨?_,by simpa only [Bounded,abs_neg] using a.ref⟩
  convert a.err.neg using 1
  funext t x;ring

theorem sub (a : Compare c f g) (b : Compare c p q) :
    Compare c (fun t x => f t x-p t x) (fun t x => g t x-q t x) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem mul (a : Compare c f g) (b : Compare c p q) :
    Compare c (fun t x => f t x*p t x) (fun t x => g t x*q t x) := by
  refine ⟨?_,a.ref.mul b.ref⟩
  convert (a.err.mul b.left).add (b.err.mul a.ref) using 1
  funext t x;ring

theorem div_const (a : Compare c f g) (b : ℝ) :
    Compare c (fun t x => f t x/b) (fun t x => g t x/b) := by
  simp only [div_eq_mul_inv];exact a.mul (fixed c b⁻¹)

theorem pow (a : Compare c f g) (n : ℕ) :
    Compare c (fun t x => f t x^n) (fun t x => g t x^n) := by
  induction n with
  | zero => simp only [pow_zero];exact fixed c 1
  | succ n ih => simp only [pow_succ];exact ih.mul a

theorem avg (a : Compare c f g) (cf : ∀ t,Continuous (f t)) (cg : ∀ t,Continuous (g t)) :
    Compare c (fun t _ => av (f t)) (fun t _ => av (g t)) := by
  refine ⟨?_,?_⟩
  · simpa only [av_sub (cf _) (cg _)] using a.err.avg (fun t => (cf t).fun_sub (cg t))
  obtain ⟨M,p,i⟩ := a.ref
  exact ⟨M,p,i.mono (fun t h _ => av_abs (cg t) h)⟩

theorem change (a : Compare c f g) (i : ∀ t x, f t x=p t x) (j : ∀ t x,g t x=q t x) :
    Compare c p q := by rwa [←show f=p from funext (fun t => funext (i t)),←show g=q from funext
      (fun t => funext (j t))]

end Compare
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.Compare.mul
#print axioms BernoulliFlow.Evolution.Compare.avg
