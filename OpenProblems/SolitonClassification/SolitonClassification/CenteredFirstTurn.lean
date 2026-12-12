import SolitonClassification.ExactTurnPhysical

noncomputable section
open Set Filter Real SignType
open scoped Topology
namespace ClosedSimilarity.PeriodicSupportProfile

/-- For a positive-curvature segment beginning at the center and ending
at the first curvature zero, the total turn is strictly above pi. -/
theorem positive_first_turn {a L l r : ℝ} (z : PeriodicSupportProfile a 0 L)
    (ha : 0 < a) (lr : l < r) (kl : z.k l = 0) (pl : z.p l = 0) (ql : z.q l = 0)
    (kr : z.k r = 0) (kp : ∀ s ∈ Ioo l r, 0 < z.k s) :
    π < ∫ s in l..r,z.k s := by
  let θ := fun s => ∫ t in l..s, z.k t
  have dt (s : ℝ) : HasDerivAt θ (z.k s) s := intervalIntegral.integral_hasDerivAt_right
    (z.continuous_k.intervalIntegrable l s) z.continuous_k.stronglyMeasurable.stronglyMeasurableAtFilter
    z.continuous_k.continuousAt
  have start : θ l = 0 := by simp [θ]
  have sm : StrictMonoOn θ (Icc l r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc l r)
      (fun s _ => (dt s).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro s hs
    rw [(dt s).deriv]
    exact kp s hs
  have vr : z.v r ≤ 0 := by
    by_contra! pos
    have sig := eventually_nhdsWithin_sign_eq_of_deriv_pos (f:=z.k) (by rwa [(z.dk r).deriv]) kr
    have near : ∀ᶠ s in 𝓝[<] r, l < s := nhdsWithin_le_nhds (lt_mem_nhds lr)
    have left : ∀ᶠ s in 𝓝[<] r, sign (z.k s) = sign (s-r) := nhdsWithin_le_nhds sig
    obtain ⟨s,⟨hs,ls⟩,sr⟩ := ((left.and near).and self_mem_nhdsWithin).exists
    change s < r at sr
    rw [sign_neg (sub_neg.mpr sr)] at hs
    exact ((sign_eq_neg_one_iff.mp hs).not_ge (kp s ⟨ls,sr⟩).le)
  change π < θ r
  by_contra! short
  have range (s : ℝ) (hs : s ∈ Ioo l r) : 0 < θ s ∧ θ s < π := by
    have low := sm (left_mem_Icc.mpr lr.le) (Ioo_subset_Icc_self hs) hs.1
    have hi := sm (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr lr.le) hs.2
    rw [start] at low
    exact ⟨low,hi.trans_le short⟩
  have support (s : ℝ) (hs : s ∈ Ioo l r) : z.p s < 0 := by
    let H := fun t => z.p t * cos (θ s - θ t) - z.q t * sin (θ s - θ t)
    have dH (t : ℝ) : HasDerivAt H (-sin (θ s - θ t)) t := by
      have dc := (dt t).const_sub (θ s)
      apply (((z.dp t).mul dc.cos).sub ((z.dq t).mul dc.sin)).congr_deriv
      ring
    have dec : StrictAntiOn H (Icc l s) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc l s)
        (fun t _ => (dH t).continuousAt.continuousWithinAt)
      rw [interior_Icc]
      intro t ht
      have tr : t ∈ Ioo l r := ⟨ht.1,ht.2.trans hs.2⟩
      have lo := sm (Ioo_subset_Icc_self tr) (Ioo_subset_Icc_self hs) ht.2
      rw [(dH t).deriv]
      exact neg_neg_of_pos (sin_pos_of_pos_of_lt_pi (sub_pos.mpr lo)
        (by linarith [(range s hs).2,(range t tr).1]))
    have h := dec (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1
    simpa [H,pl,ql] using h
  let W := fun t => z.v t * sin (θ t) - z.k t ^ 2 / 2 * cos (θ t)
  have dw (t : ℝ) : HasDerivAt W (z.force t * sin (θ t)) t := by
    apply (((z.dv t).mul (dt t).sin).sub ((((z.dk t).pow 2).div_const 2).mul
      (dt t).cos)).congr_deriv
    simp only [force,Pi.pow_apply]; ring
  have inc : StrictMonoOn W (Icc l r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc l r)
      (fun t _ => (dw t).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    rw [(dw t).deriv]
    have fp : 0 < z.force t := by
      rw [force,zero_mul,sub_zero]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos ha) (support t ht)
    exact mul_pos fp (sin_pos_of_pos_of_lt_pi (range t ht).1 (range t ht).2)
  have good := inc (left_mem_Icc.mpr lr.le) (right_mem_Icc.mpr lr.le) lr
  have tr := sm (left_mem_Icc.mpr lr.le) (right_mem_Icc.mpr lr.le) lr
  rw [start] at tr
  have bad := mul_nonpos_of_nonpos_of_nonneg vr (sin_nonneg_of_nonneg_of_le_pi tr.le short)
  exact bad.not_gt (by simpa [W,kl,kr,start] using good)

private theorem rising_piece {a L l r : ℝ} (z : PeriodicSupportProfile a 0 L)
    (lr : l < r) (kl : z.k l = 0) (vl : 0 < z.v l) (kr : z.k r = 0) :
    ∃ m ∈ Ioc l r, z.k m = 0 ∧ ∀ s ∈ Ioo l m, 0 < z.k s := by
  have sig := eventually_nhdsWithin_sign_eq_of_deriv_pos (f:=z.k) (by rwa [(z.dk l).deriv]) kl
  have right : ∀ᶠ t in 𝓝[>] l, sign (z.k t) = sign (t-l) := nhdsWithin_le_nhds sig
  have pos : ∀ᶠ t in 𝓝[>] l, 0 < z.k t := by
    filter_upwards [right,self_mem_nhdsWithin] with t ht lt
    change l < t at lt
    rw [sign_pos (sub_pos.mpr lt)] at ht
    exact sign_eq_one_iff.mp ht
  obtain ⟨u,lu,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (show {t | 0 < z.k t} ∈ 𝓝[>] l from pos)
  change l < u at lu
  have ur : u < r := by
    by_contra! ru
    exact (show 0 < z.k r from h ⟨lr,ru⟩).ne' kr
  let Z := Icc u r ∩ z.k ⁻¹' ({0} : Set ℝ)
  have compact : IsCompact Z := isCompact_Icc.inter_right (isClosed_singleton.preimage z.continuous_k)
  obtain ⟨m,hm,minimum⟩ := compact.exists_isMinOn (f:=id)
    (show Z.Nonempty from ⟨r,right_mem_Icc.mpr ur.le,kr⟩) continuous_id.continuousOn
  refine ⟨m,⟨lu.trans_le hm.1.1,hm.1.2⟩,hm.2,?_⟩
  intro s hs
  by_cases su : s ≤ u
  · exact h ⟨hs.1,su⟩
  by_contra! bad
  obtain ⟨t,ht,zero⟩ := intermediate_value_Icc' (le_of_not_ge su) z.continuous_k.continuousOn
    (show (0:ℝ) ∈ Icc (z.k s) (z.k u) from ⟨bad,(show 0 < z.k u from h ⟨lu,le_rfl⟩).le⟩)
  have mt : m ≤ t := minimum (show t ∈ Z from
    ⟨⟨ht.1,ht.2.trans (hs.2.le.trans hm.1.2)⟩,zero⟩)
  exact (not_lt_of_ge (mt.trans ht.2)) hs.2


private theorem rising_cost {a L l r : ℝ} (z : PeriodicSupportProfile a 0 L)
    (ha : 0 < a) (lr : l < r) (kl : z.k l = 0) (pl : z.p l = 0) (ql : z.q l = 0)
    (vl : 0 < z.v l) (kr : z.k r = 0) : π < ∫ s in l..r,|z.k s| := by
  obtain ⟨m,hm,km,kp⟩ := rising_piece z lr kl vl kr
  have span := z.positive_first_turn ha hm.1 kl pl ql km kp
  have first := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) hm.1.le
    (z.continuous_k.intervalIntegrable ..) (z.continuous_k.abs.intervalIntegrable ..)
    (fun s _ => le_abs_self (z.k s))
  have sub := intervalIntegral.integral_mono_interval (μ:=MeasureTheory.volume) le_rfl hm.1.le hm.2
    (Eventually.of_forall (fun t => abs_nonneg (z.k t))) (z.continuous_k.abs.intervalIntegrable l r)
  exact span.trans_le (first.trans sub)

private def mirror_first {a L : ℝ} (z : PeriodicSupportProfile a 0 L) : PeriodicSupportProfile a 0 L where
  k s := -z.k s
  v s := -z.v s
  p s := -z.p s
  q := z.q
  dk s := (z.dk s).neg
  dv s := by apply (z.dv s).neg.congr_deriv; ring
  dp s := by apply (z.dp s).neg.congr_deriv; ring
  dq s := by apply (z.dq s).congr_deriv; ring
  periodic_k s := congrArg Neg.neg (z.periodic_k s)
  periodic_v s := congrArg Neg.neg (z.periodic_v s)
  periodic_p s := congrArg Neg.neg (z.periodic_p s)
  periodic_q := z.periodic_q


open RadialTurns

private theorem first_joint_simple {a L:ℝ} (z:PeriodicSupportProfile a 0 L) (len:0<L) {t:ℝ}
    (hk:z.k t=0) (hp:z.p t=0) : z.v t≠0 := by
  intro hv
  let straight:ℝ→State:=fun s=>![0,0,0,s-t+z.q t]
  have ds (s:ℝ) : HasDerivAt straight (field a 0 (straight s)) s := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp only [straight,field,Matrix.cons_val_zero,Matrix.cons_val_one] <;>
      first | simpa using (hasDerivAt_const s (0:ℝ)) | simpa using ((hasDerivAt_id s).sub_const t).add_const (z.q t)
  have same:state z t=straight t:=by ext i;fin_cases i <;> simp [state,straight,hk,hv,hp]
  have diff:=congrFun (congrFun (state_unique (state_deriv z) ds same) (t+L)) 3
  change z.q (t+L)=t+L-t+z.q t at diff
  rw [z.periodic_q t] at diff
  linarith


/-- Every later curvature zero, including a zero where the sign does not
change, costs more than pi of absolute turning from a centered inflection. -/
theorem centered_zero_cost {a L l r : ℝ} (z : PeriodicSupportProfile a 0 L)
    (hL : 0 < L) (lr : l < r) (kl : z.k l = 0) (pl : z.p l = 0) (ql : z.q l = 0)
    (kr : z.k r = 0) : π < ∫ s in l..r,|z.k s| := by
  have ha := z.dilation_pos hL
  rcases lt_or_gt_of_ne (first_joint_simple z hL kl pl) with neg|pos
  · have h := rising_cost z.mirror_first ha lr
      (by simp [mirror_first,kl]) (by simp [mirror_first,pl]) ql
      (neg_pos.mpr neg) (by simp [mirror_first,kr])
    simpa only [mirror_first,abs_neg] using h
  exact rising_cost z ha lr kl pl ql pos kr

theorem zero_centered_cost {a L l r : ℝ} (z : PeriodicSupportProfile a 0 L)
    (hL : 0 < L) (lr : l < r) (kl : z.k l = 0)
    (kr : z.k r = 0) (pr : z.p r = 0) (qr : z.q r = 0) :
    π < ∫ s in l..r,|z.k s| := by
  have sym (s : ℝ) := (z.centered_inflection_reflection r kr pr qr s).1
  have zero : z.k (2*r-l) = 0 := by rw [sym,kl,neg_zero]
  have same : (∫ s in l..r,|z.k s|) = ∫ s in r..2*r-l,|z.k s| := by
    calc
      _ = ∫ s in l..r,|z.k (2*r-s)| := by simp_rw [sym,abs_neg]
      _ = _ := by rw [intervalIntegral.integral_comp_sub_left (f:=fun s => |z.k s|),
        show 2*r-r = r by ring]
  rw [same]
  exact z.centered_zero_cost hL (by linarith) kr pr qr zero

end ClosedSimilarity.PeriodicSupportProfile
#print axioms ClosedSimilarity.PeriodicSupportProfile.centered_zero_cost
