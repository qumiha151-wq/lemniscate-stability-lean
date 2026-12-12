import SolitonClassification.ArcData

noncomputable section
open Set Filter Real SignType
open scoped Topology
namespace ClosedSimilarity.BernAdj
open BernoulliComparison

variable {k v w θ : ℝ → ℝ} {l r : ℝ}

private theorem arc_wronskian_increases (lr : l < r) (dt : ∀ s, HasDerivAt θ (k s) s)
    (dk : ∀ s, HasDerivAt k (v s) s) (dv : ∀ s, HasDerivAt v (w s) s)
    (sm : StrictMonoOn θ (Icc l r))
    (force : ∀ s ∈ Ioo l r, 0 ≤ w s + 2 / 9 * k s ^ 3)
    (start : θ l = 0) (stop : θ r ≤ 3 * π / 2) :
    MonotoneOn (wronskian k v θ) (Icc l r) := by
  have d := wronskian_deriv dt dk dv
  have m := sm.monotoneOn
  apply monotoneOn_of_deriv_nonneg (convex_Icc l r) (continuous_iff_continuousAt.mpr
    (fun s => (d s).continuousAt)).continuousOn (fun s _ => (d s).differentiableAt.differentiableWithinAt)
  rw [interior_Icc]
  intro s hs
  have lo := m (left_mem_Icc.mpr lr.le) (Ioo_subset_Icc_self hs) hs.1.le
  have hi := m (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr lr.le) hs.2.le
  rw [(d s).deriv]
  exact mul_nonneg (force s hs)
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

private theorem arc_ratio_increases (lr : l < r) (dt : ∀ s, HasDerivAt θ (k s) s)
    (dk : ∀ s, HasDerivAt k (v s) s) (dv : ∀ s, HasDerivAt v (w s) s)
    (sm : StrictMonoOn θ (Icc l r))
    (force : ∀ s ∈ Ioo l r, 0 ≤ w s + 2 / 9 * k s ^ 3)
    (start : θ l = 0) (kl : k l = 0) (stop : θ r ≤ 3 * π / 2) :
    MonotoneOn (ratio k θ) (Ioo l r) := by
  have m := arc_wronskian_increases lr dt dk dv sm force start stop
  have d (s : ℝ) (hs : s ∈ Ioo l r) :
      HasDerivAt (ratio k θ) (wronskian k v θ s / (√(sin (2 * θ s / 3)))^3) s := by
    have lo := sm (left_mem_Icc.mpr lr.le) (Ioo_subset_Icc_self hs) hs.1
    have hi := sm (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr lr.le) hs.2
    have p : 0 < sin (2 * θ s / 3) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have sp := sqrt_pos.mpr p
    have dr := (((dt s).const_mul 2).div_const 3).sin.sqrt p.ne'
    apply ((dk s).div dr sp.ne').congr_deriv
    rw [wronskian]
    field_simp
    ring_nf at p ⊢
    rw [sq_sqrt p.le]
  apply monotoneOn_of_deriv_nonneg (convex_Ioo l r)
    (fun s hs => (d s hs).continuousAt.continuousWithinAt)
  · rw [isOpen_Ioo.interior_eq]
    exact fun s hs => (d s hs).differentiableAt.differentiableWithinAt
  rw [isOpen_Ioo.interior_eq]
  intro s hs
  have h := m (left_mem_Icc.mpr lr.le) (Ioo_subset_Icc_self hs) hs.1.le
  rw [show wronskian k v θ l = 0 by simp [wronskian,kl,start]] at h
  rw [(d s hs).deriv]
  exact div_nonneg h (by positivity)


private theorem positive_initial {u : ℝ} (lu : l < u) (kl : k l = 0)
    (dk : ∀ s, HasDerivAt k (v s) s) (nv : v l ≠ 0) (kn : ∀ s ∈ Ioo l u, 0 ≤ k s) :
    0 < v l := by
  rcases lt_or_gt_of_ne nv with neg|pos
  · have sig := eventually_nhdsWithin_sign_eq_of_deriv_neg (f:=k) (by rwa [(dk l).deriv]) kl
    have near : ∀ᶠ s in 𝓝[>] l, s < u := nhdsWithin_le_nhds (gt_mem_nhds lu)
    have left : ∀ᶠ s in 𝓝[>] l, sign (k s) = sign (l-s) := nhdsWithin_le_nhds sig
    obtain ⟨s,⟨hs,su⟩,ls⟩ := ((left.and near).and self_mem_nhdsWithin).exists
    change l < s at ls
    rw [sign_neg (sub_neg.mpr ls)] at hs
    exact ((sign_eq_neg_one_iff.mp hs).not_ge (kn s ⟨ls,su⟩)).elim
  exact pos

private theorem positive_segment (lr : l < r) (dt : ∀ s, HasDerivAt θ (k s) s)
    (dk : ∀ s, HasDerivAt k (v s) s) (dv : ∀ s, HasDerivAt v (w s) s)
    (sm : StrictMonoOn θ (Icc l r))
    (force : ∀ s ∈ Ioo l r, 0 ≤ w s + 2 / 9 * k s ^ 3)
    (start : θ l = 0) (kl : k l = 0) (stop : θ r = 3 * π / 2)
    (vl : 0 < v l) (s : ℝ) (hs : s ∈ Ioo l r) : 0 < k s := by
  have sig := eventually_nhdsWithin_sign_eq_of_deriv_pos (f:=k) (by rwa [(dk l).deriv]) kl
  have near : ∀ᶠ t in 𝓝[>] l, t < s := nhdsWithin_le_nhds (gt_mem_nhds hs.1)
  have right : ∀ᶠ t in 𝓝[>] l, sign (k t) = sign (t-l) := nhdsWithin_le_nhds sig
  obtain ⟨t,⟨ht,ts⟩,lt⟩ := ((right.and near).and self_mem_nhdsWithin).exists
  change l < t at lt
  rw [sign_pos (sub_pos.mpr lt)] at ht
  have ti : t ∈ Ioo l r := ⟨lt,ts.trans hs.2⟩
  have m := arc_ratio_increases lr dt dk dv sm force start kl stop.le
  have low := sm (left_mem_Icc.mpr lr.le) (Ioo_subset_Icc_self ti) lt
  have high := sm (Ioo_subset_Icc_self ti) (right_mem_Icc.mpr lr.le) ti.2
  have p : 0 < ratio k θ t := div_pos (sign_eq_one_iff.mp ht)
    (sqrt_pos.mpr (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
  have pos := p.trans_le (m ti hs ts.le)
  by_contra! neg
  exact pos.not_ge (div_nonpos_of_nonpos_of_nonneg neg (sqrt_nonneg _))

/-- Extract one complete angle interval from an arbitrary noncircular
pure similarity profile satisfying the reverse cubic inequality.
The interval starts at a rising, centered inflection and ends at turn
3π/2. The right endpoint can be an ordinary interior point of the leaf. -/
theorem arc_geometry {a L : ℝ} (z : PeriodicSupportProfile a 0 L)
    (ha : 0 < a) (hL : 0 < L)
    (cap : ∀ s, 5 / 18 * z.k s ^ 4 ≤ z.k s * z.force s)
    (nc : ¬∃ K, ∀ s, z.k s = K) :
    ∃ A : ArcData, A.a = a ∧ z.k A.l = 0 ∧ z.p A.l = 0 ∧ z.q A.l = 0 ∧
      A.y A.l = a - 5 / 6 * z.v A.l ^ 2 := by
  have align (s : ℝ) : 0 ≤ z.k s * z.force s :=
    (show 0 ≤ 5 / 18 * z.k s ^ 4 by positivity).trans (cap s)
  obtain ⟨l,r,lr,_,kl,kr,pl,ql,_,_,vr,inside⟩ := z.nonnegative_leaf ha hL align nc
  let w := fun s => z.force s - z.k s ^ 3 / 2
  have dv (s : ℝ) : HasDerivAt z.v (w s) s := by
    apply (z.dv s).congr_deriv
    dsimp only [w,PeriodicSupportProfile.force]
    ring
  have kn (s : ℝ) (hs : s ∈ Ioo l r) := (inside s hs).1
  have diff (s : ℝ) (hs : s ∈ Ioo l r) : 0 ≤ w s + 2/9*z.k s ^ 3 := by
    rcases (kn s hs).eq_or_lt with zero|pos
    · have fs := (inside s hs).2
      dsimp only [w]
      rw [←zero] at fs ⊢
      linarith
    apply nonneg_of_mul_nonneg_right _ pos
    dsimp only [w]
    linarith only [cap s]
  let θ := fun s => ∫ t in l..s, z.k t
  have dt (s : ℝ) : HasDerivAt θ (z.k s) s := intervalIntegral.integral_hasDerivAt_right
    (z.continuous_k.intervalIntegrable l s) z.continuous_k.stronglyMeasurable.stronglyMeasurableAtFilter
    z.continuous_k.continuousAt

  have sm := z.leaf_angle_strict inside dt
  have start : θ l = 0 := by simp [θ]
  have stop : 3 * π / 2 ≤ θ r := by
    by_contra! short
    have mono := arc_wronskian_increases lr dt z.dk dv sm diff start short.le
    have tp := sm (left_mem_Icc.mpr lr.le) (right_mem_Icc.mpr lr.le) lr
    have pos := sin_pos_of_pos_of_lt_pi (by linarith : 0 < 2 * θ r / 3) (by linarith)
    have h := mono (left_mem_Icc.mpr lr.le) (right_mem_Icc.mpr lr.le) lr.le
    simp only [wronskian,start,kl,kr] at h
    norm_num at h
    linarith [mul_neg_of_neg_of_pos vr pos]
  have ct := continuous_iff_continuousAt.mpr (fun s => (dt s).continuousAt)
  obtain ⟨u,hu,e⟩ := intermediate_value_Icc lr.le ct.continuousOn
    (show 3 * π / 2 ∈ Icc (θ l) (θ r) from ⟨by linarith [pi_pos],stop⟩)
  have lu : l < u := lt_of_le_of_ne hu.1 (by rintro rfl; linarith [pi_pos])
  have smu : StrictMonoOn θ (Icc l u) := sm.mono (Icc_subset_Icc le_rfl hu.2)
  have du (s : ℝ) (hs : s ∈ Ioo l u) := diff s ⟨hs.1,hs.2.trans_le hu.2⟩
  have mono := arc_wronskian_increases lu dt z.dk dv smu du start e.le
  have fl : z.force l = 0 := by simp [PeriodicSupportProfile.force,pl]
  have nv := (z.aligned_joint_center ha hL (by norm_num : (0:ℝ)<1) (fun s _ => align s) kl fl).1
  have vl := positive_initial lr kl z.dk nv kn
  have kp := positive_segment lu dt z.dk dv smu du start kl e vl
  let x := fun s => 2 * θ s / 3
  let D := fun s => z.force s - 5 / 18 * z.k s ^ 3
  let Z := fun s => a * z.q s - 5 / 6 * z.k s * z.v s
  let Y := fun s => a - 5 / 6 * (z.v s ^ 2 + z.k s ^ 4 / 9)
  have dD (s : ℝ) : HasDerivAt D (z.k s * Z s) s := by
    apply ((((z.dp s).const_mul (-a)).sub ((z.dq s).const_mul 0)).sub
      (((z.dk s).pow 3).const_mul (5/18))).congr_deriv
    simp only [Z]; ring
  have dn (s : ℝ) (hs : s ∈ Icc l u) : 0 ≤ D s := by
    have cc := continuous_iff_continuousAt.mpr (fun t => (dD t).continuousAt)
    have inc : Ioo l u ⊆ {t | 0 ≤ D t} := by
      intro t ht
      change 0 ≤ D t
      have h := du t ht
      dsimp only [w] at h
      dsimp only [D]
      linarith only [h]
    have all := (isClosed_le continuous_const cc).closure_subset_iff.mpr inc
    rw [closure_Ioo lu.ne] at all
    exact all hs
  have cmp (s : ℝ) (hs : s ∈ Icc l u) : 0 ≤ z.v s * sin (x s) - z.k s ^ 2 * cos (x s) / 3 := by
    have h := mono (left_mem_Icc.mpr lu.le) hs hs.1
    rw [show wronskian z.k z.v θ l = 0 by simp [wronskian,kl,start],wronskian] at h
    dsimp only [x]
    linarith only [h]
  have xi (s : ℝ) (hs : s ∈ Ioo l u) : x s ∈ Ioo (0:ℝ) π := by
    have lo := smu (left_mem_Icc.mpr lu.le) (Ioo_subset_Icc_self hs) hs.1
    have hi := smu (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr lu.le) hs.2
    dsimp only [x]
    exact ⟨by linarith,by linarith⟩
  have dv' (s : ℝ) : HasDerivAt z.v (D s - 2 / 9 * z.k s ^ 3) s := by
    apply (dv s).congr_deriv
    dsimp only [w,D]; ring
  have dZ (s : ℝ) : HasDerivAt Z (Y s - 11 / 6 * z.k s * D s) s := by
    apply (((z.dq s).const_mul a).sub (((z.dk s).const_mul (5/6)).mul (z.dv s))).congr_deriv
    simp only [Y,D,PeriodicSupportProfile.force]; ring
  have dY (s : ℝ) : HasDerivAt Y (-(5/3) * z.v s * D s) s := by
    apply (((((z.dv s).pow 2).add (((z.dk s).pow 4).div_const 9)).const_mul (5/6)).const_sub a).congr_deriv
    simp only [D,PeriodicSupportProfile.force]; ring
  let A : ArcData := ⟨l,u,a,z.k,z.v,x,D,Z,Y,lu,ha,kl,vl,by simp [x,start],
    by dsimp only [x]; rw [e]; ring, by simp [D,fl,kl],by simp [Z,ql,kl],
    kp,xi,dn,cmp,z.dk,dv',fun s => ((dt s).const_mul 2).div_const 3,dD,dZ,dY⟩
  refine ⟨A,rfl,kl,pl,ql,?_⟩
  change Y l = a - 5 / 6 * z.v l ^ 2
  simp [Y,kl]

end ClosedSimilarity.BernAdj
#print axioms ClosedSimilarity.BernAdj.arc_geometry
