import LengthGrowth.Smoothing.CurveRates

/-! # Control of all normalized curvature energies from the bending bound -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace LengthGrowth.Smoothing


theorem no_upcross {f : ℝ → ℝ} {a b M : ℝ} (ab : a≤b)
    (hd : ∀ t∈Icc a b,DifferentiableAt ℝ f t)
    (rate : ∀ t∈Icc a b,M≤f t → deriv f t≤0)
    (lo : f a≤M) : f b≤M := by
  by_contra! hi
  have cf : ContinuousOn f (Icc a b) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have cl : IsClosed {t | t∈Icc a b ∧ f t≤M} :=
    isClosed_Icc.isClosed_le cf continuousOn_const
  have k := isCompact_Icc.of_isClosed_subset cl (fun x hx => hx.1)
  obtain ⟨s,hs⟩ := k.exists_isGreatest ⟨a,⟨le_rfl,ab⟩,lo⟩
  have sb : s<b := lt_of_le_of_ne hs.1.1.2 (by
    intro e;rw [e] at hs;exact hi.not_ge hs.1.2)
  have sub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1.1.1
  obtain ⟨x,hx,d⟩ := exists_deriv_eq_slope f sb (cf.mono sub)
    (fun t ht => (hd t (sub (Ioo_subset_Icc_self ht))).differentiableWithinAt)
  have v := sub (Ioo_subset_Icc_self hx)
  have up : M≤f x := le_of_not_ge (fun l => hx.1.not_ge (hs.2 (show x∈_ from ⟨v,l⟩)))
  have n := rate x v up
  rw [d] at n
  exact (div_pos (sub_pos.mpr (hs.1.2.trans_lt hi)) (sub_pos.mpr sb)).not_ge n

variable (c : ForwardImmersion) (hf : c.IsNormalFEF)
include hf

theorem bounded_from {B a : ℝ} (bp : 1≤B) (ap : 0<a)
    (cap : ∀ t,a≤t → 2*c.normalizedProduct t≤B) (i : ℕ) :
    ∃ M : ℝ,1≤M ∧ ∀ t,a≤t → A (slice c t) i≤M := by
  cases i with
  | zero =>
    refine ⟨B,bp,fun t ht => ?_⟩
    rw [←Q_eq c _ (ap.le.trans ht),Q_zero];exact cap t ht
  | succ i =>
    obtain ⟨M,mp,m⟩ := Q_threshold c i bp hf
    refine ⟨max M (Q c (i+1) a),mp.trans (le_max_left ..),fun t ht => ?_⟩
    rw [←Q_eq c _ (ap.le.trans ht)]
    apply no_upcross ht (fun v hv => (Q_d c i hf (ap.trans_le hv.1)).differentiableAt)
      _ (le_max_right ..)
    intro v hv hv'
    have vp := ap.trans_le hv.1
    apply (m v vp (cap v hv.1) ((le_max_left ..).trans hv')).trans
    rw [Q_eq c _ vp.le]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (A_nonneg _ _)) (by positivity)

/-- A uniform eventual bending bound controls every arclength derivative.
One common starting time suffices for all the orders. -/
theorem bounded {B : ℝ} (cap : ∀ᶠ t in atTop,2*c.normalizedProduct t≤B) :
    ∃ a : ℝ,0<a ∧ ∀ i : ℕ,∃ M : ℝ,1≤M ∧ ∀ t,a≤t → A (slice c t) i≤M := by
  obtain ⟨a,h⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and cap)
  have ap := (h a le_rfl).1
  exact ⟨a,ap,fun i => bounded_from c hf (le_max_left 1 B) ap
    (fun t ht => (h t ht).2.trans (le_max_right ..)) i⟩

end LengthGrowth.Smoothing

#print axioms LengthGrowth.Smoothing.bounded
