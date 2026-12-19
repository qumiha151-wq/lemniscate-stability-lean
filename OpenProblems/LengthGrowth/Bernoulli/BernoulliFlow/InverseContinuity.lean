import BernoulliFlow.InverseRate

/-! # Joint continuity and the chain rule along a relabeling -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Evolution

open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning OneTurnFlow
open Contraction Entry
theorem inverse_joint {f u : ℝ → ℝ → ℝ}
    (cf : ∀ y, Continuous (fun t => f t y))
    (m : ∀ t,StrictMono (f t))
    (i : ∀ t x,f t (u t x)=x) :
    Continuous (Function.uncurry u) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,x⟩
  apply tendsto_order.mpr
  constructor
  · intro y a
    have b := m t (show y < u t x from a)
    rw [i] at b
    have p : Continuous (fun z : ℝ × ℝ => f z.1 y) := (cf y).comp continuous_fst
    filter_upwards [Tendsto.eventually_lt (p.tendsto (t,x))
      (continuous_snd.tendsto (t,x)) b] with z h
    exact (m z.1).lt_iff_lt.mp (by simp only [Function.uncurry,i];exact h)
  · intro y a
    have b := m t (show u t x < y from a)
    rw [i] at b
    have p : Continuous (fun z : ℝ × ℝ => f z.1 y) := (cf y).comp continuous_fst
    filter_upwards [Tendsto.eventually_lt (continuous_snd.tendsto (t,x))
      (p.tendsto (t,x)) b] with z h
    exact (m z.1).lt_iff_lt.mp (by simp only [Function.uncurry,i];exact h)

theorem material_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} {u : ℝ → ℝ} {t v : ℝ} {a b : E}
    (h : DifferentiableAt ℝ (Function.uncurry f) (t,u t))
    (p : HasDerivAt (fun s => f s (u t)) a t)
    (q : HasDerivAt (f t) b (u t))
    (m : HasDerivAt u v t) :
    HasDerivAt (fun s => f s (u s)) (a+v • b) t := by
  let L := fderiv ℝ (Function.uncurry f) (t,u t)
  have d : HasFDerivAt (Function.uncurry f) L (t,u t) := h.hasFDerivAt
  have u1 : L (1,0)=a :=
    (d.comp_hasDerivAt (l:=Function.uncurry f) t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (u t)))).unique p
  have u2 : L (0,1)=b :=
    (d.comp_hasDerivAt (l:=Function.uncurry f) (u t) ((hasDerivAt_const (u t) t).prodMk (hasDerivAt_id' _))).unique q
  apply (d.comp_hasDerivAt (l:=Function.uncurry f) t ((hasDerivAt_id' t).prodMk m)).congr_deriv
  rw [show ((1:ℝ),v)= (1,0)+v • ((0,1) : ℝ × ℝ) by ext <;> simp,
    map_add,map_smul,u1,u2]
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.inverse_joint
#print axioms BernoulliFlow.Evolution.material_chain
