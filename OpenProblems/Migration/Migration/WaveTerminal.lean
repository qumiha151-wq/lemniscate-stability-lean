import Migration.WaveMaximum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace MigrationGeometry.Wave
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

theorem future {f : ℝ → ℝ} {a x d : ℝ} (lt : x < a) (hf : HasDerivAt f d x)
    (h : ∀ y ∈ Icc x a, f y ≤ f x) : d ≤ 0 := by
  have ha : ∀ᶠ y in 𝓝[>] x, y < a :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds lt)
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
  filter_upwards [ha,self_mem_nhdsWithin] with y hy hyx
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h y ⟨le_of_lt hyx,hy.le⟩))
    (sub_nonneg.mpr (le_of_lt hyx))

/-- A terminal bound propagates in reverse time on the circle.
    A real multiplier allows both signs in the same proof. -/
theorem terminal {f j d h c : ℝ → ℝ → ℝ} {a b P k : ℝ} (hab : a ≤ b) (hp : 0 < P)
    (cont : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc 0 P))
    (per : ∀ t ∈ Icc a b, Function.Periodic (f t) P)
    (ht : ∀ t ∈ Icc a b, ∀ x, HasDerivAt (fun r => f r x)
      (h t x * f t x - d t x * c t x) t)
    (hd : ∀ t ∈ Icc a b, ∀ x, 0 < d t x)
    (hx : ∀ t ∈ Icc a b, ∀ x, HasDerivAt (f t) (j t x / d t x) x)
    (hj : ∀ t ∈ Icc a b, ∀ x, HasDerivAt (j t) (c t x) x)
    (pot : ∀ t ∈ Icc a b, ∀ x, 0 < k + h t x)
    {C : ℝ} (hc : 0 ≤ C) (m : ℝ) (endbd : ∀ x, m * f b x ≤ C)
    (s : ℝ) (hs : s ∈ Icc a b) (x : ℝ) :
    Real.exp (k * s) * (m * f s x) ≤ Real.exp (k * b) * C := by
  let K := Icc a b ×ˢ Icc (0:ℝ) P
  have CK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have NK : K.Nonempty := ⟨(a,0),left_mem_Icc.mpr hab,left_mem_Icc.mpr hp.le⟩
  let g : ℝ × ℝ → ℝ := fun u => Real.exp (k * u.1) * (m * f u.1 u.2)
  have cg : ContinuousOn g K :=
    ((continuous_const.mul continuous_fst).rexp.continuousOn).mul (continuousOn_const.mul cont)
  obtain ⟨⟨t,y⟩,⟨Ht,Hy⟩,mx⟩ := CK.exists_isMaxOn NK cg
  have le (r : ℝ) (hr : r ∈ Icc a b) (z : ℝ) :
      Real.exp (k * r) * (m * f r z) ≤ Real.exp (k * t) * (m * f t y) := by
    obtain ⟨w,hw,ew⟩ := (per r hr).exists_mem_Ico₀ hp z
    rw [ew]
    exact mx (show (r,w) ∈ K from ⟨hr,hw.1,hw.2.le⟩)
  apply le_trans (le s hs x)
  rcases Ht.2.eq_or_lt with rfl|lt
  · exact mul_le_mul_of_nonneg_left (endbd y) (Real.exp_pos _).le
  have ep := Real.exp_pos (k*t)
  by_contra! hh
  have fm := (mul_lt_mul_iff_right₀ ep).mp
    ((mul_zero _).trans_lt ((mul_nonneg (Real.exp_pos _).le hc).trans_lt hh))
  have c0 : m * c t y ≤ 0 := by
    apply peak (f := fun z => m * f t z) (j := fun z => m * j t z)
      (hd t Ht) _ ((hj t Ht y).const_mul m)
    · exact fun z => (mul_le_mul_iff_right₀ ep).mp (le t Ht z)
    · intro z
      rw [mul_div_assoc]
      exact (hx t Ht z).const_mul m
  have dd := future lt ((((hasDerivAt_id' t).const_mul k).exp).mul ((ht t Ht y).const_mul m))
    (fun r hr => le r ⟨Ht.1.trans hr.1,hr.2⟩ y)
  have z := mul_pos ep (mul_pos (pot t Ht y) fm)
  have w := mul_nonpos_of_nonneg_of_nonpos (mul_pos ep (hd t Ht y)).le c0
  linarith only [dd,z,w]

end MigrationGeometry.Wave
#print axioms MigrationGeometry.Wave.terminal
