import SolitonClassification.Spiral.UniversalOffset
import SolitonClassification.Spiral.RotatingProjections

/-! # The negative limit of every bounded frozen past on the forward side -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

open Spiral Spiral.Frame
variable {p v : Vector4} {s t a b c r q : ℝ}

theorem ice_zero (v : Vector4) : ice v 0=v := by simp

theorem lengthSq_eq (v : Vector4) (t : ℝ) : lengthSq (ice v t)=lengthSq v := by
  have d (s : ℝ) : HasDerivAt (fun r => lengthSq (ice v r)) 0 s := by
    apply (((ice_p v s).pow 2).add ((ice_q v s).pow 2)).congr_deriv
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  exact (is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt)
    (fun u => (d u).deriv) t 0).trans (by rw [ice_zero])

theorem drop_d (v : Vector4) (t : ℝ) :
    HasDerivAt (fun s => drop (ice v s)) (ice v t 2^2) t := by
  apply (((((ice_k v t).pow 2).div_const 2).mul (ice_q v t)).add
    ((ice_v v t).mul (ice_p v t))).neg.congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply]
  ring

theorem stationary (h : lengthSq v=1) (g : 0<v 3)
    (k : ∀ t, drop (ice v t)=c) : v=Spiral.axis := by
  have i (t : ℝ) : ice v t 2=0 := by
    have a := (drop_d v t).unique ((hasDerivAt_const t c).congr_of_eventuallyEq
      (Eventually.of_forall k))
    nlinarith
  have j (t : ℝ) : 0<(ice v t 3)^2 := by
    have a := (lengthSq_eq v t).trans h
    rw [lengthSq,i] at a
    linarith
  have l (t : ℝ) : ice v t 0=0 := by
    have a := (ice_p v t).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall i))
    exact neg_eq_zero.mp ((mul_eq_zero.mp a).resolve_right (by
      intro f
      have u := j t
      rw [f] at u
      norm_num at u))
  have z := (ice_k v 0).unique ((hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall l))
  have m := i 0
  have f := l 0
  rw [ice_zero] at z m f
  funext t
  fin_cases t <;> simp [Spiral.axis,z,m,f]
  unfold lengthSq at h
  nlinarith

end

/-! ## Compactness on the negative half-line identifies the asymptotic state -/

section

open Spiral Spiral.Frame
variable {p v : Vector4} {s t a b c r q : ℝ}

variable {α : Type} {l : Filter α}
open Metric

theorem ice_limit {f : α → Vector4} {x : α → ℝ}
    (i : Tendsto f l (𝓝 p)) (j : Tendsto x l (𝓝 t)) :
    Tendsto (fun n => ice (f n) (x n)) l (𝓝 (ice p t)) :=
  (travel_c.tendsto ((0,0,p),t)).comp
    ((tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds i)).prodMk_nhds j)

theorem back_drop {K : Set Vector4} (k : IsCompact K)
    (e : ∀ t ≤ 0, ice p t ∈ K) :
    ∃ c, Tendsto (fun t => drop (ice p t)) atBot (𝓝 c) := by
  have d : Monotone (fun t => drop (ice p t)) :=
    monotone_of_hasDerivAt_nonneg (drop_d p) fun t => sq_nonneg _
  obtain ⟨c,h⟩ := k.bddBelow_image drop_c.continuousOn
  refine ⟨_,tendsto_atBot_ciInf d ⟨c,?_⟩⟩
  rintro _ ⟨t,rfl⟩
  exact le_trans (h (mem_image_of_mem drop (e _ (min_le_left 0 t)))) (d (min_le_right 0 t))

theorem past_rest {K : Set Vector4} (k : IsCompact K) (h : lengthSq p=1)
    (b : ∀ u ∈ K, 0<u 3) (e : ∀ t ≤ 0, ice p t ∈ K) :
    Tendsto (ice p) atBot (𝓝 Spiral.axis) := by
  obtain ⟨c,d⟩ := back_drop k e
  rw [Metric.tendsto_nhds]
  intro ε g
  by_contra i
  rw [not_eventually] at i
  obtain ⟨y,j,f⟩ := frequently_iff_seq_forall.mp (i.and_eventually (eventually_le_atBot 0))
  obtain ⟨z,m,φ,o,u⟩ := k.tendsto_subseq (x:=fun n => ice p (y n))
    (fun n => e _ (f n).2)
  have a : lengthSq z=1 := tendsto_nhds_unique ((length_c.tendsto z).comp u)
    (tendsto_const_nhds.congr fun n => (h.symm.trans (lengthSq_eq p (y (φ n))).symm))
  have w : z=Spiral.axis := by
    apply stationary (c:=c) a (b _ m)
    intro t
    have v := d.comp (tendsto_atBot_add_const_right atTop t (j.comp o.tendsto_atTop))
    have zt : Tendsto (fun n => ice (ice p (y (φ n))) t) atTop (𝓝 (ice z t)) :=
      ice_limit u tendsto_const_nhds
    apply tendsto_nhds_unique ((drop_c.tendsto _).comp zt)
    exact v.congr fun n => congrArg drop (shift (travel_d 0 0 p) (y (φ n)) t)
  rw [w] at u
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp u ε g).exists
  exact (f (φ n)).1 hn

theorem quiet (h : lengthSq p=1) (e : ∀ t ≤ 0, ‖ice p t-Spiral.axis‖≤1/10^8) : Calm p := by
  refine ⟨past_rest (isCompact_closedBall Spiral.axis (1/10^8)) h ?_ ?_,e⟩
  · intro u m
    rw [Metric.mem_closedBall,dist_eq_norm] at m
    have b := (norm_le_pi_norm (u-Spiral.axis) 3).trans m
    change |u 3 - 1| ≤ 1/10^8 at b
    linarith [(abs_le.mp b).1]
  · intro t g
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact e t g

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.stationary
#print axioms ClosedSimilarity.Limits.Excess.past_rest
#print axioms ClosedSimilarity.Limits.Excess.quiet
