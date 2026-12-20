import SolitonClassification.Mirror.AxisEndpoint

/-! # Changing orientation at a mirror mark while retaining the same fast phase -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

def Sign (σ : ℝ) := σ=1 ∨ σ= -1

def orient (σ : ℝ) (z : State) : State :=
  ((z.1.1,σ*z.1.2),(z.2.1.1,σ*z.2.1.2),σ*z.2.2)

def signedOrbit (σ a H : ℝ) := orient σ (orbit a H)

theorem orient_d {z : ℝ → State} {v : State} {x : ℝ} (d : HasDerivAt z v x) (σ : ℝ) :
    HasDerivAt (fun t => orient σ (z t)) (orient σ v) x := by
  have a : HasDerivAt (fun r => (z r).1.1) v.1.1 x := d.fst.fst
  have b : HasDerivAt (fun r => (z r).1.2) v.1.2 x := d.fst.snd
  have c : HasDerivAt (fun r => (z r).2.1.1) v.2.1.1 x := d.snd.fst.fst
  have e : HasDerivAt (fun r => (z r).2.1.2) v.2.1.2 x := d.snd.fst.snd
  have f : HasDerivAt (fun r => (z r).2.2) v.2.2 x := d.snd.snd
  exact (a.prodMk (b.const_mul σ)).prodMk ((c.prodMk (e.const_mul σ)).prodMk (f.const_mul σ))

variable {σ : ℝ} (h : Sign σ)
include h

theorem Sign.sq : σ^2=1 := by rcases h with rfl|rfl <;> norm_num
theorem Sign.ne : σ≠0 := by rcases h with rfl|rfl <;> norm_num

theorem reflection_mean (x y ψ : ℝ) :
    Reflection.projection x (σ*y) (σ*ψ)=σ*Reflection.projection x y ψ := by
  rcases h with rfl|rfl
  · simp
  simp only [Reflection.projection,Cubic.re,Cubic.im,neg_one_mul,mul_neg,sin_neg,cos_neg,neg_sq]
  ring

theorem orientation_law (m x y w ψ : ℝ) :
    orient σ (velocity m x y w ψ)=velocity m x (σ*y) w (σ*ψ) := by
  simp only [orient,velocity,reflection_mean h,mul_pow,h.sq]
  ext <;> ring

theorem signed_d {a : ℝ} (d : 0<a) (H : ℝ) :
    HasDerivAt (signedOrbit σ a) (velocity (1/width a H) (abscissa a H) (σ*ordinate a H)
      (width a H) (σ*Reflection.bearing a H)) H := by
  have v := orient_d (orbit_d d H) σ
  rw [orientation_law h] at v
  exact v

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.reflection_mean
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.signed_d
