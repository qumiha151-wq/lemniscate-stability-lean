import SolitonClassification.BernoulliArcReverse

noncomputable section
open Set Filter SignType MeasureTheory Real
open scoped Topology
namespace ClosedSimilarity.PeriodicSupportProfile

/-- The sign test k+F chooses a whole excursion even if curvature
has extra quadratic contacts in the interior. -/
theorem nonnegative_leaf {a L : ℝ} (z : PeriodicSupportProfile a 0 L)
    (ha : 0 < a) (hL : 0 < L)
    (align : ∀ s, 0 ≤ z.k s * z.force s)
    (nc : ¬∃ K, ∀ s, z.k s = K) :
    ∃ l r, l < r ∧ r ≤ l+L ∧ z.k l = 0 ∧ z.k r = 0 ∧ z.p l = 0 ∧ z.q l = 0 ∧
      z.p r = 0 ∧ z.q r = 0 ∧ z.v r < 0 ∧
      ∀ s ∈ Ioo l r, 0 ≤ z.k s ∧ 0 < z.k s + z.force s := by
  obtain ⟨⟨n,hn⟩,⟨p,hp⟩⟩ := z.both_curvature_excursions ha hL nc
  have rms := z.curvatureRMS_pos ha hL
  have kn : z.k n < 0 := by linarith
  have kp : 0 < z.k p := by linarith
  let g := fun s => z.k s + z.force s
  have cf : Continuous z.force := (continuous_const.mul z.continuous_p).sub (continuous_const.mul z.continuous_q)
  have per : Function.Periodic g L := fun s => by simp only [g,force,z.periodic_p s,z.periodic_q s,z.periodic_k s]
  have gn (s : ℝ) (neg : z.k s < 0) : g s < 0 :=
    add_neg_of_neg_of_nonpos neg (nonpos_of_mul_nonneg_right (align s) neg)
  have gp (s : ℝ) (pos : 0 < z.k s) : 0 < g s :=
    add_pos_of_pos_of_nonneg pos (nonneg_of_mul_nonneg_right (align s) pos)
  have center (s : ℝ) (zero : g s = 0) :
      z.k s = 0 ∧ z.v s ≠ 0 ∧ z.p s = 0 ∧ z.q s = 0 := by
    have ks : z.k s = 0 := by
      rcases lt_trichotomy (z.k s) 0 with h|h|h
      · exact ((gn s h).ne zero).elim
      · exact h
      exact ((gp s h).ne' zero).elim
    have fs : z.force s = 0 := by simpa [g,ks] using zero
    exact ⟨ks,z.aligned_joint_center ha hL (by norm_num : (0:ℝ)<1) (fun t _ => align t) ks fs⟩
  obtain ⟨l,r,lr,gl,gr,inside⟩ := BernoulliComparison.curvature_component (g:=g)
    (z.continuous_k.add cf) per hL (gn n kn) (gp p kp)
  have period : r ≤ l+L := by
    by_contra! bad
    have h := inside (l+L) ⟨by linarith,bad⟩
    rw [per,gl] at h
    exact lt_irrefl _ h
  obtain ⟨kl,_,pl,ql⟩ := center l gl
  obtain ⟨kr,nv,pr,qr⟩ := center r gr
  have knn (s : ℝ) (hs : s ∈ Ioo l r) : 0 ≤ z.k s :=
    le_of_not_gt (fun bad => (gn s bad).not_ge (inside s hs).le)
  have vr : z.v r < 0 := by
    rcases lt_or_gt_of_ne nv with neg|pos
    · exact neg
    have sig := eventually_nhdsWithin_sign_eq_of_deriv_pos (f:=z.k) (by rwa [(z.dk r).deriv]) kr
    have near : ∀ᶠ s in 𝓝[<] r, l < s := nhdsWithin_le_nhds (lt_mem_nhds lr)
    have signleft : ∀ᶠ s in 𝓝[<] r, sign (z.k s) = sign (s-r) := nhdsWithin_le_nhds sig
    obtain ⟨s,⟨hs,ls⟩,sr⟩ := ((signleft.and near).and self_mem_nhdsWithin).exists
    change s < r at sr
    rw [sign_neg (sub_neg.mpr sr)] at hs
    exact ((sign_eq_neg_one_iff.mp hs).not_ge (knn s ⟨ls,sr⟩)).elim
  exact ⟨l,r,lr,period,kl,kr,pl,ql,pr,qr,vr,fun s hs => ⟨knn s hs,inside s hs⟩⟩

private theorem eq_on_segment {f : ℝ → ℝ} {l r s d c : ℝ} (df : HasDerivAt f d s)
    (same : ∀ t ∈ Ioo l r, f t = c) (hs : s ∈ Ioo l r) : d = 0 := by
  apply df.unique
  apply (hasDerivAt_const s c).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  exact same t ht

theorem leaf_angle_strict {a L l r : ℝ} (z : PeriodicSupportProfile a 0 L)
    (inside : ∀ s ∈ Ioo l r, 0 ≤ z.k s ∧ 0 < z.k s + z.force s)
    {θ : ℝ → ℝ} (dt : ∀ s, HasDerivAt θ (z.k s) s) : StrictMonoOn θ (Icc l r) := by
  have ct := continuous_iff_continuousAt.mpr (fun s => (dt s).continuousAt)
  have m : MonotoneOn θ (Icc l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc l r) ct.continuousOn
      (fun s _ => (dt s).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro s hs
    rw [(dt s).deriv]
    exact (inside s hs).1
  intro x hx y hy xy
  apply lt_of_le_of_ne (m hx hy xy.le)
  intro eq
  have sub : Ioo x y ⊆ Ioo l r := Ioo_subset_Ioo hx.1 hy.2
  have flat (s : ℝ) (hs : s ∈ Ioo x y) : θ s = θ x := by
    have mem := Ioo_subset_Icc_self (sub hs)
    exact le_antisymm ((m mem hy hs.2.le).trans_eq eq.symm) (m hx mem hs.1.le)
  have k0 (s : ℝ) (hs : s ∈ Ioo x y) : z.k s = 0 := eq_on_segment (dt s) flat hs
  have v0 (s : ℝ) (hs : s ∈ Ioo x y) : z.v s = 0 := eq_on_segment (z.dk s) k0 hs
  obtain ⟨s,hx',hy'⟩ := exists_between xy
  have hs : s ∈ Ioo x y := ⟨hx',hy'⟩
  have w0 := eq_on_segment (z.dv s) v0 hs
  have good := (inside s (sub hs)).2
  simp only [force,k0 s hs] at good w0
  linarith

end ClosedSimilarity.PeriodicSupportProfile
#print axioms ClosedSimilarity.PeriodicSupportProfile.leaf_angle_strict
