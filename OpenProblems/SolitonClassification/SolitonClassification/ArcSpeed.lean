import SolitonClassification.ArcUnique

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {b : B} {f : ℝ → E} {s t u : ℝ}

theorem control {z w : ℝ → ℝ} {A : ℝ}
    (d : ∀ x∈uIcc s t, HasDerivAt z (w x) x) (a : ∀ x∈uIcc s t, |w x|≤A) :
    |z t-z s| ≤ A*|t-s| := by
  simpa only [Real.norm_eq_abs] using
    (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le (f:=z) (f':=w)
      (fun x hx => (d x hx).hasDerivWithinAt)
      (fun x hx => by rw [Real.norm_eq_abs];exact a x hx)
      left_mem_uIcc right_mem_uIcc

def speedSq (x : E) := x .tx ^ 2 + x .ty ^ 2
def loadSq (x : E) := x .v ^ 2 + x .k ^ 4/4
def projection (b : B) (x : E) :=
  -b .dil * (-x .x*x .ty+x .y*x .tx) - b .rot*(x .x*x .tx+x .y*x .ty) +
    b .dx*x .ty-b .dy*x .tx

theorem Walk.rate (h : Walk b f s t) (i : Slot) (hu : u∈uIcc s t) :
    HasDerivAt (fun w => f w i) (F b (f u) i) u :=
  hasDerivAt_pi.mp (h u hu) i

theorem Walk.speed (h : Walk b f s t) : speedSq (f t)=speedSq (f s) := by
  have d (x : ℝ) (hx : x∈uIcc s t) :
      HasDerivAt (fun u => speedSq (f u)) 0 x := by
    apply (((h.rate .tx hx).pow 2).add ((h.rate .ty hx).pow 2)).congr_deriv
    simp only [F,field]
    ring
  have v := control (w:=fun _ => 0) (A:=0) d (fun _ _ => by simp)
  simpa [sub_eq_zero] using v

theorem Walk.load (h : Walk b f s t) (hu : u∈uIcc s t) :
    HasDerivAt (fun w => loadSq (f w)) (2*f u .v*projection b (f u)) u := by
  apply (((h.rate .v hu).pow 2).add (((h.rate .k hu).pow 4).div_const 4)).congr_deriv
  simp only [F,field,last,projection]
  ring

def rootLoad (x : E) := Real.sqrt (1+loadSq x)

theorem load_nn (x : E) : 0≤loadSq x := by unfold loadSq;positivity

theorem root_pos (x : E) : 0<rootLoad x :=
  Real.sqrt_pos.mpr (by linarith [load_nn x])

theorem root_sq (x : E) : rootLoad x ^ 2=1+loadSq x :=
  Real.sq_sqrt (by linarith [load_nn x])

theorem v_bound (x : E) : |x .v|≤rootLoad x := by
  have a := root_sq x
  unfold loadSq at a
  nlinarith only [root_pos x,a,sq_abs (x .v),show 0≤x .k^4 by positivity]

theorem Walk.root (h : Walk b f s t) (hu : u∈uIcc s t) :
    HasDerivAt (fun w => rootLoad (f w))
      (f u .v*projection b (f u) / rootLoad (f u)) u := by
  have a : 1+loadSq (f u)≠0 := by linarith [load_nn (f u)]
  apply (((h.load hu).const_add 1).sqrt a).congr_deriv
  unfold rootLoad
  ring

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.control
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Walk.speed
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Walk.root
