import LengthGrowth.Scale.Radial

/-! Dimension-free energy decay and a power saving for the growth of length. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
namespace Flow
variable [CompleteSpace V] {m : Motion V} {S : ℝ} (h : Flow m S)
include h

theorem resolve (y : Tuning) :
    Resolution y.b (stretch y.N) S m.L (m.Ecut y.a) (m.Dcut y.a) m.layerL := by
  refine ⟨h.cl,fun t ht => (h.slice t ht).pos.le,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    exact ((visible_cont (h.slice t ht).ce (m.L t)).comp (continuous_id.div_const _)).continuousOn
  · intro R hr
    have v := h.view_cont (half_pos hr)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at v
    exact v.continuousOn
  · intro t _
    rw [Motion.layerL,zero_div,visible_zero]
  · exact fun _ _ => visible_cap _ h.t0.pos _
  · intro t ht R hr
    exact (h.slice t ht).radial_rate y hr
  · intro t ht R hr
    have v := h.view_rate y ht (half_pos hr)
    rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at v

theorem growth (y : Tuning) :
    ∀ t ∈ Icc 0 S, m.L t ≤ 2*m.L 0 + 4*stretch y.N*
      (cost y.b y.β*((4*m.L 0)^y.β*m.E 0))*S^(((2:ℝ)-y.β)/4) := by
  have q := y.q
  exact (y.window.comparison h q).growth q.b0 (by linarith only [q.b1])
    (mul_nonneg (by norm_num) y.cut.over) y.hp y.small y.good (h.resolve y)
    (stretch_nn _) h.dur

end Flow

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

namespace Tuning
variable (y : Tuning)

def lengthC := 4*stretch y.N*cost y.b y.β*(4:ℝ)^y.β
def energyC := ((((4:ℝ)^y.β/(√y.a)^y.β)^(6/y.β)*512)/(6/y.β-2)) ^ (6/y.β-2)⁻¹
def C := max y.lengthC y.energyC

theorem beta : y.β < 1/4 := by linarith only [y.small]
theorem beta2 : 0 < 6-2*y.β := by linarith only [y.small]
theorem denom : 0 < 6/y.β-2 :=
  sub_pos.mpr ((lt_div_iff₀ y.hp).mpr (by linarith only [y.small]))
theorem Cpos : 0 < y.C := by
  have a := y.q.a0
  have b := y.denom
  apply lt_of_lt_of_le _ (le_max_right ..)
  unfold energyC
  positivity

theorem exponent : (6/y.β-2)⁻¹ = y.β/(6-2*y.β) := by
  have p := y.hp.ne'
  rw [div_sub' p,inv_div]
  ring

theorem energy_display {L E S : ℝ} (a : 0 < L) (b : 0 < E) (d : 0 < S) :
    ((((4*L)^y.β*E/(√y.a)^y.β)^(6/y.β)*512)/
      ((6/y.β-2)*S)) ^ (6/y.β-2)⁻¹ =
    y.energyC*(L^y.β*E)^((3:ℝ)/(3-y.β))*S^(-y.β/(6-2*y.β)) := by
  have h := y.q.a0
  have q := y.denom
  have g : 0 < 3-y.β := by linarith only [y.small]
  have u : 6/y.β*(6/y.β-2)⁻¹ = 3/(3-y.β) := by
    rw [y.exponent]
    have p := y.hp.ne'
    have r := y.beta2.ne'
    rw [← mul_div_assoc,div_mul_cancel₀ _ p,div_eq_div_iff r g.ne']
    ring
  have i : (4*L)^y.β*E/(√y.a)^y.β =
      ((4:ℝ)^y.β/(√y.a)^y.β)*(L^y.β*E) := by
    rw [Real.mul_rpow (by norm_num) a.le]
    ring
  rw [i,Real.mul_rpow (by positivity) (by positivity)]
  have w (x v : ℝ) : x*v*512 / ((6/y.β-2)*S) =
      (x*512/(6/y.β-2))*v*S⁻¹ := by rw [div_mul_eq_div_div]; ring
  rw [w,Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity : 0 ≤ L^y.β*E),u,
    Real.inv_rpow d.le,← Real.rpow_neg d.le,show -(6/y.β-2)⁻¹ =
      -y.β/(6-2*y.β) by rw [y.exponent,neg_div] ]
  rfl

end Tuning

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

universe u

namespace Flow
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {m : Motion V} {S : ℝ} (h : Flow m S)
include h

theorem length_bound (y : Tuning) (t : ℝ) (ht : t ∈ Icc 0 S) :
    m.L t ≤ 2*m.L 0 + y.C*((m.L 0)^y.β*m.E 0)*S^(((2:ℝ)-y.β)/4) := by
  have b : 0 < m.L 0 := h.t0.pos
  have e : 0 < m.E 0 := h.t0.energy_pos
  have j := h.dur
  refine (h.growth y t ht).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) b.le]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (le_max_left y.lengthC y.energyC) (by positivity))
  unfold Tuning.lengthC
  exact le_of_eq (by ring)

theorem energy_bound (y : Tuning) :
    m.E S ≤ y.C*((m.L 0)^y.β*m.E 0)^((3:ℝ)/(3-y.β))*S^(-y.β/(6-2*y.β)) := by
  have b : 0 < m.L 0 := h.t0.pos
  have e : 0 < m.E 0 := h.t0.energy_pos
  have j := h.dur
  refine (h.power_decay y).trans ?_
  rw [y.energy_display b e j]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right y.lengthC y.energyC) (by positivity)) (by positivity)

end Flow

/-- A single choice of the constants works for all complete real inner
product spaces and all the smooth solutions on their given time intervals. -/
theorem dimension_free :
    ∃ (a β C : ℝ), 0 < a ∧ 0 < β ∧ β < 1/4 ∧ 0 < C ∧
    ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      {m : Motion V} {S : ℝ}, Flow m S →
      (∀ t ∈ Icc 0 S, ∀ R : ℝ, 0 ≤ R →
        R^β*account (m.Ecut a) (m.Dcut a) t R ≤ (4*m.L 0)^β*m.E 0) ∧
      (∀ t ∈ Icc 0 S, m.L t ≤ 2*m.L 0 + C*((m.L 0)^β*m.E 0)*S^(((2:ℝ)-β)/4)) ∧
      m.E S ≤ C*((m.L 0)^β*m.E 0)^((3:ℝ)/(3-β))*S^(-β/(6-2*β)) := by
  let y := universal
  refine ⟨y.a,y.β,y.C,y.q.a0,y.hp,y.beta,y.Cpos,?_⟩
  intro V _ _ _ m S h
  exact ⟨fun _ ht _ hr => h.all_scales y ht hr,h.length_bound y,h.energy_bound y⟩

end

end LengthGrowth.Scale
