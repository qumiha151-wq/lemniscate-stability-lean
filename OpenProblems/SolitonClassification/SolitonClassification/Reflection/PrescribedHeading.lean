import SolitonClassification.Reflection.RealizedTurns

/-! # Exact right-angle endpoints and two inequivalent limiting ratios for one prescribed angle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

variable {a : ℝ} {T u H : Data ℝ} {Z : Path State}

theorem Realized.angle_eq (p : Realized a T u H Z) :
    ∀ᶠ j : ℕ in atTop, rotation (slice Z j)=π*(1+T j/(j:ℝ)^2) := by
  filter_upwards [p.actual] with j h
  rw [←h.2.2.2]
  have := h.1
  field_simp
  ring

theorem Realized.end_limit (p : Realized a T u H Z) :
    Tendsto (fun j : ℕ => slice Z j 1) atTop (𝓝 (far a)) := by
  have k := p.top (right_mem_Icc.mpr zero_le_one)
  rw [reference,mul_one,orbit_quarter p.ratio.1] at k
  rw [←k]
  exact (Z.continuous.tendsto _).comp
    (ENat.tendsto_natCast_nhds_top.prodMk_nhds tendsto_const_nhds)

theorem right_angle :
    ∃ (u H : Data ℝ) (Z : Path State), Realized target 0 u H Z ∧
      ∀ᶠ j : ℕ in atTop, (slice Z j 1).2.1.2=π/2 := by
  obtain ⟨u,H,Z,p⟩ := realize (T:=0) target_bounds target_simple.2.ne target_simple.1
  refine ⟨u,H,Z,p,?_⟩
  filter_upwards [p.angle_eq] with j h
  simp only [rotation,ContinuousMap.zero_apply,zero_div,add_zero,mul_one] at h
  linarith

theorem two_readings (i : T ⊤∈Ioo bottom edge) :
    ∃ (a b : ℝ) (u v H K : Data ℝ) (Z W : Path State), a≠b ∧
      Realized a T u H Z ∧ Realized b T v K W ∧
      ∀ᶠ j : ℕ in atTop, u j≠v j ∧ rotation (slice Z j)=rotation (slice W j) ∧
        (slice Z j 1).2.1.1≠(slice W j 1).2.1.1 := by
  obtain ⟨a,b,l,m,n,f,g,y,z⟩ := two_levels i
  obtain ⟨u,H,Z,p⟩ := realize l y.ne' f
  obtain ⟨v,K,W,q⟩ := realize m z.ne g
  have s := (u.continuous.tendsto ⊤).comp ENat.tendsto_natCast_nhds_top
  have t := (v.continuous.tendsto ⊤).comp ENat.tendsto_natCast_nhds_top
  rw [p.root] at s
  rw [q.root] at t
  have w : a^2≠b^2 := fun e => n ((sq_eq_sq₀ l.1.le m.1.le).mp e)
  refine ⟨a,b,u,v,H,K,Z,W,n,p,q,?_⟩
  filter_upwards [(s.sub t).eventually_ne (sub_ne_zero.mpr n),p.angle_eq,q.angle_eq,
    (p.end_limit.snd_nhds.fst_nhds.fst_nhds.sub
      q.end_limit.snd_nhds.fst_nhds.fst_nhds).eventually_ne (sub_ne_zero.mpr w)] with j e x1 x2 c
  exact ⟨sub_ne_zero.mp e,x1.trans x2.symm,sub_ne_zero.mp c⟩

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.right_angle
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.two_readings
