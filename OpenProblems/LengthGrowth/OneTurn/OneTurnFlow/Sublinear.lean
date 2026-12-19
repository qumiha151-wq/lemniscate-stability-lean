import OneTurnFlow.SpeedBound

/-! # An elementary comparison for sublinear motion -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning ClosedSimilarity.Turning.Physical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace OneTurnFlow


theorem decrease {f g : ℝ → ℝ} {a b : ℝ}
    (d : ∀ t, a≤t → HasDerivAt f (g t) t)
    (n : ∀ t, a≤t → g t≤0) (ab : a≤b) : f b≤f a := by
  have m := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a) (f:=f) (f':=g)
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => (d t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => n t (interior_subset ht))
  exact m (mem_Ici.mpr le_rfl) (mem_Ici.mpr ab) ab

theorem tracking {f g F G : ℝ → ℝ} {a t ε : ℝ}
    (d : ∀ x, a≤x → HasDerivAt f (F x) x ∧ HasDerivAt g (G x) x ∧ |F x| ≤ ε*G x)
    (ht : a≤t) : |f t| ≤ |f a| + ε*(g t-g a) := by
  have u := decrease (f:=fun x => f x-ε*g x) (g:=fun x => F x-ε*G x)
    (fun x h => (d x h).1.sub ((d x h).2.1.const_mul ε))
    (fun x h => sub_nonpos.mpr (abs_le.mp (d x h).2.2).2) ht
  have v := decrease (f:=fun x => -f x-ε*g x) (g:=fun x => -F x-ε*G x)
    (fun x h => (d x h).1.neg.sub ((d x h).2.1.const_mul ε))
    (fun x h => sub_nonpos.mpr (neg_le.mpr (abs_le.mp (d x h).2.2).1)) ht
  rw [abs_le]
  constructor <;> linarith only [u,v,le_abs_self (f a),neg_le_abs (f a)]

/-- Neither the comparison scale nor the function need be increasing. -/
theorem sublinear {f g L F G : ℝ → ℝ} (ltop : Tendsto L atTop atTop)
    (control : ∀ᶠ x in atTop,g x ≤ L x)
    (d : ∀ ε : ℝ,0<ε → ∀ᶠ x in atTop,HasDerivAt f (F x) x ∧
      HasDerivAt g (G x) x ∧ |F x| ≤ ε*G x) :
    Tendsto (fun t => |f t| / L t) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · filter_upwards [ltop.eventually (eventually_gt_atTop 0)] with t ht
    exact hb.trans_le (div_nonneg (abs_nonneg _) ht.le)
  obtain ⟨a,ha⟩ := eventually_atTop.mp (d (b/2) (half_pos hb))
  have z : Tendsto (fun t => (|f a|-b/2*g a)/L t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ltop
  filter_upwards [eventually_ge_atTop a,control,ltop.eventually (eventually_gt_atTop 0),
    z.eventually (gt_mem_nhds (half_pos hb))] with t ht c lp h
  rw [div_lt_iff₀ lp] at h ⊢
  linarith only [tracking ha ht,h,mul_le_mul_of_nonneg_left c (half_pos hb).le]

end OneTurnFlow

#print axioms OneTurnFlow.sublinear
