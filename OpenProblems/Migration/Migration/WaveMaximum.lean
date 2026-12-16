import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.Field.Periodic
import Mathlib.Tactic.Linarith

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace MigrationGeometry.Wave
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

/-- A maximum of a one-dimensional field controls the first
    derivative of a positive multiple of its derivative. -/
theorem peak {f j d : ℝ → ℝ} {x c : ℝ} (hd : ∀ y, 0 < d y)
    (hf : ∀ y, HasDerivAt f (j y / d y) y)
    (hj : HasDerivAt j c x) (h : ∀ y, f y ≤ f x) : c ≤ 0 := by
  have h0 : IsLocalMax f x := Eventually.of_forall h
  have j0 := (div_eq_zero_iff.mp (h0.hasDerivAt_eq_zero (hf x))).resolve_right (hd x).ne'
  by_contra! hc
  have ev := ((hasDerivAt_iff_tendsto_slope_left_right.mp hj).2).eventually
    (lt_mem_nhds hc)
  obtain ⟨b,hb,H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ev
  obtain ⟨z,hz,hder⟩ := exists_deriv_eq_slope f hb
    (continuous_iff_continuousAt.mpr (fun y => (hf y).continuousAt) |>.continuousOn)
    (fun y _ => (hf y).differentiableAt.differentiableWithinAt)
  have c1 : 0 < slope j x z := H hz
  rw [slope_def_field,j0,sub_zero] at c1
  have jz : 0 < j z := by
    by_contra! h'
    exact c1.not_ge (div_nonpos_of_nonpos_of_nonneg h' (sub_nonneg.mpr hz.1.le))
  rw [(hf z).deriv] at hder
  exact (div_pos jz (hd z)).not_ge
    (hder.trans_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h b)) (sub_nonneg.mpr hb.le)))

theorem past {f : ℝ → ℝ} {a x d : ℝ} (lt : a < x) (hf : HasDerivAt f d x)
    (h : ∀ y ∈ Icc a x, f y ≤ f x) : 0 ≤ d := by
  have ha : ∀ᶠ y in 𝓝[<] x, a < y :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds lt)
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hf).1
  filter_upwards [ha,self_mem_nhdsWithin] with y hy hyx
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (h y ⟨hy.le,le_of_lt hyx⟩))
    (sub_nonpos.mpr (le_of_lt hyx))

/-- Comparison on a spatial circle with variable flux coefficient,
    allowing a loss of either sign against a scalar comparison function. -/
theorem circle {f j d h c : ℝ → ℝ → ℝ} {a b P : ℝ} (hab : a ≤ b) (hp : 0 < P)
    (cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc 0 P))
    (per : ∀ t ∈ Icc a b, Function.Periodic (f t) P)
    (ht : ∀ t ∈ Icc a b, ∀ x, HasDerivAt (fun r => f r x) (h t x) t)
    (hd : ∀ t ∈ Icc a b, ∀ x, 0 < d t x)
    (hx : ∀ t ∈ Icc a b, ∀ x, HasDerivAt (f t) (j t x / d t x) x)
    (hj : ∀ t ∈ Icc a b, ∀ x, HasDerivAt (j t) (c t x) x)
    (sub : ∀ t ∈ Icc a b, ∀ x, c t x ≤ 0 → h t x ≤ 0)
    {C : ℝ} (start : ∀ x, f a x ≤ C) (x : ℝ) : f b x ≤ C := by
  let K := Icc a b ×ˢ Icc (0:ℝ) P
  have CK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have NK : K.Nonempty := ⟨(a,0),left_mem_Icc.mpr hab,left_mem_Icc.mpr hp.le⟩
  have test (ε : ℝ) (he : 0 < ε) : f b x - ε * (b - a) ≤ C := by
    let g : ℝ × ℝ → ℝ := fun u => f u.1 u.2 - ε * (u.1 - a)
    have cg : ContinuousOn g K :=
      cont.sub (continuousOn_const.mul (continuous_fst.continuousOn.sub continuousOn_const))
    obtain ⟨⟨t,y⟩,⟨Ht,Hy⟩,mx⟩ := CK.exists_isMaxOn NK cg
    have le (s : ℝ) (hs : s ∈ Icc a b) (z : ℝ) :
        f s z - ε * (s - a) ≤ f t y - ε * (t - a) := by
      obtain ⟨w,hw,ew⟩ := (per s hs).exists_mem_Ico₀ hp z
      rw [ew]
      exact mx (show (s,w) ∈ K from ⟨hs,hw.1,hw.2.le⟩)
    apply le_trans (le b (right_mem_Icc.mpr hab) x)
    rcases Ht.1.eq_or_lt with rfl|lt
    · simpa using start y
    have h1 := peak (hd t Ht) (hx t Ht) (hj t Ht y) (fun z => by linarith [le t Ht z])
    have h2 := past lt ((ht t Ht y).sub (((hasDerivAt_id' t).sub_const a).const_mul ε))
      (fun s hs => le s ⟨hs.1,hs.2.trans Ht.2⟩ y)
    linarith [sub t Ht y h1]
  have h0 : Tendsto (fun ε : ℝ => f b x - ε * (b - a)) (𝓝[>] 0) (𝓝 (f b x)) := by
    have l : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := f b x)).sub (l.mul_const (b-a))
  exact le_of_tendsto h0 (eventually_mem_nhdsWithin.mono fun _ h => test _ h)

end MigrationGeometry.Wave
#print axioms MigrationGeometry.Wave.circle
