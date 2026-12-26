import SolitonClassification.NearMinimum.TwoEndIntegral

/-! # The base angle at a signed cut is determined by its frozen past -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Spiral
namespace Passage

open Center
variable {σ q B C s x t a b L : ℝ} {w : Family} {v : Vector4} {f : Leg}

theorem Flow.curvature (u : Flow f a b) : ContinuousOn f.k (Ici 0) :=
  fun _ i => (u.dk _ i).continuousAt.continuousWithinAt

theorem Flow.angle (u : Flow f a b) (i : 0≤s) :
    HasDerivAt (Center.angle f) (f.k s) s := angle_d u.curvature i

def Family.angle (w : Family) (n : ℕ) := Center.angle (w.f n) (w.duration n)

def returning (v : Vector4) : Leg :=
  ⟨fun x => ice v (-x) 0,fun x => ice v (-x) 1,fun x => -ice v (-x) 2,
    fun x => ice v (-x) 3⟩

theorem returning_c (v : Vector4) : Continuous (returning v).k :=
  (continuous_apply 0).comp ((travel_d 0 0 v).cont.comp continuous_neg)

theorem returning_d (v : Vector4) (x : ℝ) :
    HasDerivAt (returning v).k (-(returning v).v x) x := by
  apply ((ice_k v (-x)).comp x (hasDerivAt_id' x).neg).congr_deriv
  simp [returning]

theorem linear_decay (k : ∀ t≥0, |f.k t|≤C*tail t) :
    Tendsto (fun t => t*f.k t) atTop (𝓝 0) := by
  have a := (k 0 le_rfl)
  rw [tail_zero,mul_one] at a
  have b := (abs_nonneg _).trans a
  have h := χ_limit.const_mul (1000*C)
  rw [mul_zero] at h
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ h
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t i
  rw [abs_mul,abs_of_nonneg i]
  refine (mul_le_mul (show t≤1000+t by linarith) (k _ i) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [tail,show χ t^3=χ t^2*χ t by ring,χ_sq i]
  have m : 0<1000+t := by positivity
  field_simp

namespace Depart
variable (p : Depart w σ q B)
include p

theorem returning_limit (g : Inlet q (Excess.flip σ v)) (i : 0≤x) :
    Tendsto (fun n => (w.f n).k (w.duration n-x)) atTop (𝓝 ((returning v).k x)) := by
  have y := Lift.exit p (Lift.same_exit p g) tendsto_id
    (tendsto_const_nhds (x:= -x)) (neg_nonpos.mpr i)
    (Eventually.of_forall fun _ => neg_nonpos.mpr i)
  exact y.apply_nhds 0

theorem incoming_bound (g : Inlet q (Excess.flip σ v)) :
    ∃ C>0, ∀ t≥0, |(returning v).k t|≤C*tail t := by
  obtain ⟨C,i,k⟩ := p.enclosed
  refine ⟨C,i,?_⟩
  intro t h
  refine le_of_tendsto_of_tendsto (p.returning_limit g h).abs
    ((tail_eval _ p.long t).const_mul _) ?_
  filter_upwards [k,p.long.eventually (eventually_ge_atTop t)] with n e a
  have h := (e.components (show w.duration n-t∈Icc 0 (w.duration n) from
    ⟨sub_nonneg.mpr a,sub_le_self _ h⟩)).1
  simpa only [envelope,sub_sub_cancel,add_comm] using h

end Depart
end Passage

end

/-! ## Convergence of the base angles at equal signed cuts -/

section
open Excess Spiral
namespace Passage

open Center
variable {σ q B C s x t a b L : ℝ} {w : Family} {v : Vector4} {f : Leg}

namespace Depart
variable (p : Depart w σ q B)
include p

theorem angle_control :
    ∃ C, Integral.Controlled w.duration (fun n => angle (w.f n)) (fun n => (w.f n).k) C := by
  obtain ⟨C,i,k⟩ := p.enclosed
  refine ⟨C,p.long,i.le,?_⟩
  filter_upwards [p.section_data,k] with n u v
  exact ⟨u.toFlow.curvature.mono Icc_subset_Ici_self,
    fun _ j => ⟨u.toFlow.angle j.1,(v.components j).1⟩⟩

theorem end_angle (g : Inlet q (Excess.flip σ v)) (h : Tendsto (angle (returning v)) atTop (𝓝 L)) :
    Tendsto w.angle atTop (𝓝 L) := by
  obtain ⟨_,y⟩ := p.angle_control
  have e : Integral.Matches (fun n => (w.f n).k) (fun _ => 0) (fun _ => 0) := by
    refine ⟨continuousOn_const,?_⟩
    intro x i
    exact ⟨hasDerivAt_const _ _,(Lift.center p tendsto_id tendsto_const_nhds i
      (Eventually.of_forall fun _ => i)).apply_nhds 0⟩
  have k : Integral.Matches (Integral.reflect w.duration (fun n => (w.f n).k))
      (angle (returning v)) (returning v).k :=
    ⟨(returning_c v).continuousOn,fun _ i =>
      ⟨angle_d (returning_c v).continuousOn i,p.returning_limit g i⟩⟩
  have t := y.ends e k (L:=0) (M:=L) (by simp) (by simpa using h)
  simp only [Center.angle_zero,sub_zero,zero_add] at t
  exact t

theorem both_angles {z : Family} (r : Depart z σ q B) :
    ∃ L, Tendsto w.angle atTop (𝓝 L) ∧ Tendsto z.angle atTop (𝓝 L) := by
  obtain ⟨v,g,_⟩ := p.at_exit
  obtain ⟨_,a,b⟩ := p.incoming_bound g
  obtain ⟨L,h⟩ := converges (returning_c v) b a.le
  exact ⟨L,p.end_angle g h,r.end_angle g h⟩

end Depart
end Passage

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.linear_decay
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Depart.incoming_bound
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Depart.end_angle
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Depart.both_angles
