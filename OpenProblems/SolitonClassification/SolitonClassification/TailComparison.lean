import SolitonClassification.ArcData

/-! Tail obstruction on a positive curvature arc. Once the modified
quantity w has a negative minimum on an initial interval, z is nonpositive
there and w must stay negative. A rotating linear functional of d and z
then decreases up to a further quarter turn in twice the angle x. -/

noncomputable section
open Set Real Filter
open scoped Topology
namespace ClosedSimilarity.BernAdj
namespace ArcData

variable (A : ArcData)

def w (s : ℝ) := A.y s + 5/3 * A.k s * A.d s

theorem dw (s : ℝ) : HasDerivAt A.w (5/3 * A.k s ^ 2 * A.z s) s := by
  exact ((A.dy s).add (((A.dk s).const_mul (5/3)).mul (A.dd s))).congr_deriv (by ring)

theorem dz_w (s : ℝ) : HasDerivAt A.z (A.w s - 7/2 * A.k s * A.d s) s := by
  exact (A.dz s).congr_deriv (by unfold w; ring)

private theorem wc : Continuous A.w :=
  continuous_iff_continuousAt.mpr (fun s => (A.dw s).continuousAt)

private theorem xc : Continuous A.x :=
  continuous_iff_continuousAt.mpr (fun s => (A.dx s).continuousAt)

private theorem x_inc : StrictMonoOn A.x (Icc A.l A.r) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) A.xc.continuousOn
  intro u hu
  rw [interior_Icc] at hu
  rw [(A.dx u).deriv]
  have p := A.kp u hu
  positivity

private theorem negative_start (s : ℝ) (hs : s ∈ Ioo A.l A.r) (neg : A.w s < 0) :
    ∃ t ∈ Icc A.l s, A.w t < 0 ∧ A.z t ≤ 0 := by
  obtain ⟨t,ht,least⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hs.1.le) A.wc.continuousOn
  refine ⟨t,ht,(least (right_mem_Icc.mpr hs.1.le)).trans_lt neg,?_⟩
  rcases ht.1.eq_or_lt with e | p
  · rw [←e,A.zl]
  have slope : 5/3 * A.k t ^ 2 * A.z t ≤ 0 := by
    apply le_of_tendsto (A.dw t).tendsto_slope_zero_left
    have n : Ioi (A.l-t) ∈ 𝓝[<] (0:ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (sub_neg.mpr p))
    filter_upwards [n,self_mem_nhdsWithin] with h hl hr
    change A.l-t < h at hl
    change h < 0 at hr
    have tm : t+h ∈ Icc A.l s := ⟨by linarith, by linarith [ht.2]⟩
    rw [smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hr.le) (sub_nonneg.mpr (least tm))
  have kp := A.kp t ⟨p,ht.2.trans_lt hs.2⟩
  exact nonpos_of_mul_nonpos_right slope (by positivity)

private theorem negative_tail {t : ℝ} (ht : t ∈ Icc A.l A.r)
    (wt : A.w t < 0) (zt : A.z t ≤ 0) :
    ∀ u ∈ Icc t A.r, A.w u < 0 := by
  intro u hu
  by_contra! pos
  let S := Icc t u ∩ A.w ⁻¹' Ici 0
  have comp : IsCompact S := isCompact_Icc.inter_right (isClosed_Ici.preimage A.wc)
  obtain ⟨b,hb,least⟩ := comp.exists_isLeast ⟨u,⟨right_mem_Icc.mpr hu.1,pos⟩⟩
  have tb : t < b := lt_of_le_of_ne hb.1.1 (fun e => wt.not_ge (e.symm ▸ hb.2))
  have sub : Ioo t b ⊆ Ioo A.l A.r := Ioo_subset_Ioo ht.1 (hb.1.2.trans hu.2)
  have zn : StrictAntiOn A.z (Icc t b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..)
      (fun x _ => (A.dz x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    have neg : A.w x < 0 := by
      by_contra! p
      exact hx.2.not_ge (least ⟨⟨hx.1.le,hx.2.le.trans hb.1.2⟩,p⟩)
    rw [(A.dz_w x).deriv]
    exact sub_neg.mpr (neg.trans_le (mul_nonneg (by have := A.kp x (sub hx); positivity)
      (A.dn x (Ioo_subset_Icc_self (sub hx)))))
  have wn : StrictAntiOn A.w (Icc t b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) A.wc.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    have zneg := (zn (left_mem_Icc.mpr tb.le) (Ioo_subset_Icc_self hx) hx.1).trans_le zt
    have kp := A.kp x (sub hx)
    rw [(A.dw x).deriv]
    exact mul_neg_of_pos_of_neg (by positivity) zneg
  exact (wn (left_mem_Icc.mpr tb.le) (right_mem_Icc.mpr tb.le) tb).not_ge
    (wt.le.trans hb.2)

private def phase (t u : ℝ) := 2 * (A.x u - A.x t)

private def test (t u : ℝ) :=
  A.z u * cos (A.phase t u) + 4/3 * A.d u * sin (A.phase t u)

private theorem dtest (t u : ℝ) :
    HasDerivAt (A.test t) ((A.w u - 31/18 * A.k u * A.d u) * cos (A.phase t u)) u := by
  have dp : HasDerivAt (A.phase t) (4/3 * A.k u) u :=
    (((A.dx u).sub_const (A.x t)).const_mul 2).congr_deriv (by ring)
  exact (((A.dz_w u).mul dp.cos).add (((A.dd u).const_mul (4/3)).mul dp.sin)).congr_deriv
    (by ring)

theorem w_nonneg_three_quarters (s : ℝ) (hs : s ∈ Ioo A.l A.r)
    (hx : A.x s ≤ 3 * π / 4) : 0 ≤ A.w s := by
  by_contra! neg
  obtain ⟨t,ht,wt,zt⟩ := A.negative_start s hs neg
  have tr := ht.2.trans_lt hs.2
  have tm : t ∈ Icc A.l A.r := ⟨ht.1,tr.le⟩
  have negtail := A.negative_tail tm wt zt
  have small := (A.x_inc.monotoneOn tm (Ioo_subset_Icc_self hs) ht.2).trans hx
  have pm : StrictMonoOn (A.phase t) (Icc t A.r) := by
    intro v hv u hu lt
    have sub : Icc t A.r ⊆ Icc A.l A.r := Icc_subset_Icc ht.1 le_rfl
    unfold phase
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (A.x_inc (sub hv) (sub hu) lt) _) (by norm_num)
  have pt : A.phase t t = 0 := by simp [phase]
  have pr : π/2 ≤ A.phase t A.r := by unfold phase; rw [A.xr]; linarith
  have cp : Continuous (A.phase t) := continuous_const.mul (A.xc.sub continuous_const)
  obtain ⟨v,hv,e⟩ := intermediate_value_Icc tr.le cp.continuousOn
    (show π/2 ∈ Icc (A.phase t t) (A.phase t A.r) from ⟨by rw [pt]; positivity,pr⟩)
  have tv : t < v := lt_of_le_of_ne hv.1 (fun eq => by rw [←eq,pt] at e; linarith [pi_pos])
  have sub : Ioo t v ⊆ Ioo A.l A.r := Ioo_subset_Ioo ht.1 hv.2
  have dec : StrictAntiOn (A.test t) (Icc t v) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..)
      (fun u _ => (A.dtest t u).continuousAt.continuousWithinAt)
    intro u hu
    rw [interior_Icc] at hu
    have um : u ∈ Icc t A.r := ⟨hu.1.le,hu.2.le.trans hv.2⟩
    have low : 0 < A.phase t u := pt ▸ pm (left_mem_Icc.mpr tr.le) um hu.1
    have high : A.phase t u < π/2 := (pm um hv hu.2).trans_eq e
    have pos := cos_pos_of_mem_Ioo (show A.phase t u ∈ Ioo (-(π/2)) (π/2) from
      ⟨by linarith [pi_pos],high⟩)
    rw [(A.dtest t u).deriv]
    apply mul_neg_of_neg_of_pos _ pos
    have kp := A.kp u (sub hu)
    exact sub_neg.mpr ((negtail u um).trans_le
      (mul_nonneg (by positivity) (A.dn u (Ioo_subset_Icc_self (sub hu)))))
  have bad := dec (left_mem_Icc.mpr tv.le) (right_mem_Icc.mpr tv.le) tv
  simp only [test,e,pt,cos_pi_div_two,sin_pi_div_two,sin_zero,cos_zero,mul_one,mul_zero,
    zero_add,add_zero] at bad
  linarith only [bad,zt,A.dn v ⟨ht.1.trans hv.1,hv.2⟩]

end ArcData

theorem nonneg_tail (A : ArcData) (s : ℝ) (hs : s ∈ Ioo A.l A.r)
    (hx : A.x s ≤ arccos (-(2:ℝ)/3)) : 0 ≤ A.y s + 5/3 * A.k s * A.d s := by
  apply A.w_nonneg_three_quarters s hs
  have low : cos (π - π/4) ≤ -(2:ℝ)/3 := by
    rw [cos_pi_sub,cos_pi_div_four]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have b := arccos_le_arccos low
  rw [arccos_cos (by linarith [pi_pos]) (by linarith [pi_pos])] at b
  exact hx.trans (b.trans_eq (by ring))

end ClosedSimilarity.BernAdj
#print axioms ClosedSimilarity.BernAdj.nonneg_tail
