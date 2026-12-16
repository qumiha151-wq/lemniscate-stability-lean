import SolitonClassification.ArcSpeed

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {b : B} {f : ℝ → E} {t u M : ℝ}

def tangentCap (x : E) := 1+speedSq x
theorem tangentCap_pos (x : E) : 0<tangentCap x := by
  unfold tangentCap speedSq
  positivity

def zone (x : E) (M : ℝ) := tangentCap x + ‖x‖ + tangentCap x * M

theorem origin_norm (x : E) (i : Slot) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

theorem segment_abs (h : u∈uIcc 0 t) : |u|≤|t| := by
  rw [mem_uIcc] at h
  rcases h with a|a
  · rw [abs_of_nonneg a.1,abs_of_nonneg (a.1.trans a.2)]
    exact a.2
  · rw [abs_of_nonpos a.2,abs_of_nonpos (a.1.trans a.2)]
    exact neg_le_neg a.1

theorem Walk.tangent (d : Walk b f 0 t) (p : u∈uIcc 0 t) :
    |f u .tx|≤tangentCap (f 0) ∧ |f u .ty|≤tangentCap (f 0) := by
  have e := (d.sub left_mem_uIcc p).speed
  unfold tangentCap
  rw [←e,speedSq]
  constructor <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg (f u .tx-1),sq_nonneg (f u .ty-1),
      sq_nonneg (f u .tx+1),sq_nonneg (f u .ty+1)]

theorem Walk.location (d : Walk b f 0 t) (m : |t|≤M) {i : Slot}
    (w : ∀ r∈uIcc 0 t, |F b (f r) i|≤tangentCap (f 0)) :
    |f t i|≤zone (f 0) M := by
  have a := control (fun r hr => d.rate i hr) w
  rw [sub_zero] at a
  have g := tangentCap_pos (f 0)
  unfold zone
  linarith only [g,abs_sub_abs_le_abs_sub (f t i) (f 0 i),origin_norm (f 0) i,
    a,mul_le_mul_of_nonneg_left m g.le]

def truncate (x : E) : E := fun i =>
  match i with
  | .k | .v => 0
  | i => x i

theorem Walk.plane (d : Walk b f 0 t) (m : |t|≤M) :
    ‖truncate (f t)‖≤zone (f 0) M := by
  have a := tangentCap_pos (f 0)
  have g := (abs_nonneg _).trans m
  have e : tangentCap (f 0)≤zone (f 0) M := by
    unfold zone
    linarith [norm_nonneg (f 0),mul_nonneg a.le g]
  have j := d.tangent right_mem_uIcc
  apply (pi_norm_le_iff_of_nonneg (a.le.trans e)).mpr
  intro i
  rw [Real.norm_eq_abs]
  cases i
  · exact d.location (i:=.x) m (fun r p => (d.tangent p).1)
  · exact d.location (i:=.y) m (fun r p => (d.tangent p).2)
  · exact j.1.trans e
  · exact j.2.trans e
  · simpa [truncate] using a.le.trans e
  · simpa [truncate] using a.le.trans e

theorem projected_bound (b : B) (A : ℝ) :
    ∃ K : ℝ, ∀ x : E, ‖truncate x‖ ≤ A → |projection b x| ≤ K := by
  have c : Continuous (projection b) := by unfold projection;fun_prop
  obtain ⟨K,h⟩ := (isCompact_closedBall (0:E) A).exists_bound_of_continuousOn c.continuousOn
  refine ⟨K,fun x hx => ?_⟩
  have a := h (truncate x) (by simpa [mem_closedBall] using hx)
  rw [Real.norm_eq_abs] at a
  exact a

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Walk.tangent
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Walk.plane
#print axioms ClosedSimilarity.ShapeMoments.Shooting.projected_bound
