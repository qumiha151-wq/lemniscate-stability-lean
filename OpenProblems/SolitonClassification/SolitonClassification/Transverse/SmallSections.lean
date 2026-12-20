import SolitonClassification.Transverse.PositiveDeparture

/-! # Every positive incoming orbit crosses all sufficiently small scalar sections -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
open FrozenStress

namespace Germ
variable {z y : Orbit}

theorem quiet (w : Incoming z) :
    ∃ s, (∀ t ≤ s, Quiet z t) ∧ 0 < total z s := by
  have a := (continuous_sin.tendsto _).comp w.angle
  have b := (continuous_cos.tendsto _).comp w.angle
  rw [sin_zero] at a
  rw [cos_zero] at b
  have p := w.curv.abs
  have q := w.slope.abs
  have h := a.abs
  rw [abs_zero] at p q h
  have l : (0:ℝ) < 1/1000 := by norm_num
  have d : ∀ᶠ t in atBot, Quiet z t := by
    filter_upwards [p.eventually (gt_mem_nhds l),q.eventually (gt_mem_nhds l),
      h.eventually (gt_mem_nhds l),b.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
      with t k v f g
    rw [Quiet,w.fs,w.gc]
    exact ⟨k.le,v.le,f.le,g.le⟩
  obtain ⟨s,j⟩ := eventually_atBot.1 (d.and w.germ)
  have v : ∀ t ≤ s, Quiet z t := fun t u => (j t u).1
  refine ⟨s,v,?_⟩
  have k := (j s le_rfl).2.2.1
  have m := Quiet.positive_form v le_rfl
  by_contra! u
  unfold total at u
  unfold Cone.form Cone.energy at m
  have t : z.v s+z.f s ≤ z.k s+z.v s+z.f s := by linarith
  nlinarith only [u,k,t,m,sq_nonneg (z.v s-z.f s),sq_nonneg (z.k s),
    pow_pos k 2,mul_nonneg_of_nonpos_of_nonpos u (by linarith : z.v s+z.f s ≤ 0)]

theorem sections (w : Incoming z) :
    ∃ b : ℝ, 0 < b ∧ ∀ q ∈ Ioc 0 b, ∃ t, (∀ x ≤ t, Quiet z x) ∧ total z t=q := by
  obtain ⟨s,k,h⟩ := quiet w
  have a : Tendsto z.f atBot (𝓝 0) := by
    have l := (continuous_sin.tendsto _).comp w.angle
    rw [sin_zero] at l
    exact l.congr fun t => (w.fs t).symm
  have d := (w.curv.add w.slope).add a
  rw [add_zero,add_zero] at d
  refine ⟨_,h,?_⟩
  intro q i
  obtain ⟨x,b,l⟩ := ((eventually_le_atBot s).and (d.eventually (gt_mem_nhds i.1))).exists
  obtain ⟨t,j,u⟩ := intermediate_value_Icc b (total_c z).continuousOn
    (show q ∈ Icc (total z x) (total z s) from ⟨l.le,i.2⟩)
  exact ⟨t,fun r g => k r (g.trans j.2),u⟩

end Germ

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Germ.sections
