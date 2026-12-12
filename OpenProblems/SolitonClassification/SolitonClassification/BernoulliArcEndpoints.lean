import SolitonClassification.BernoulliArcComparison

noncomputable section
open Set Filter SignType
open scoped Topology
namespace ClosedSimilarity.BernoulliComparison

private theorem last_zero {g : ℝ → ℝ} (cg : Continuous g) {l p : ℝ} (lp : l < p)
    (hn : g l < 0) (hp : 0 < g p) : ∃ t, t < p ∧ g t = 0 ∧ ∀ s ∈ Ioo t p, 0 < g s := by
  have zero (x : ℝ) (xp : x ≤ p) (hx : g x ≤ 0) :
      ∃ s ∈ Icc x p, g s = 0 :=
    intermediate_value_Icc xp cg.continuousOn ⟨hx,hp.le⟩
  obtain ⟨u,hu,e⟩ := zero l lp.le hn.le
  let Z := Icc l p ∩ g ⁻¹' ({0} : Set ℝ)
  have compact : IsCompact Z := isCompact_Icc.inter_right (isClosed_singleton.preimage cg)
  obtain ⟨t,ht,maximal⟩ := compact.exists_isMaxOn (f:=id) (show Z.Nonempty from ⟨u,hu,e⟩)
    continuous_id.continuousOn
  have gt : g t = 0 := ht.2
  refine ⟨t, lt_of_le_of_ne ht.1.2 (by rintro rfl; linarith), gt, ?_⟩
  intro s hs
  by_contra! neg
  obtain ⟨v,hv,ev⟩ := zero s hs.2.le neg
  have vt : v ≤ t := maximal (show v ∈ Z from
    ⟨⟨ht.1.1.trans (hs.1.le.trans hv.1), hv.2⟩,ev⟩)
  exact (not_lt_of_ge vt) (hs.1.trans_le hv.1)

theorem curvature_component {g : ℝ → ℝ} {L : ℝ} (cg : Continuous g) (per : Function.Periodic g L)
    (hL : 0 < L) {n p : ℝ} (neg : g n < 0) (pos : 0 < g p) :
    ∃ l r, l < r ∧ g l = 0 ∧ g r = 0 ∧ ∀ s ∈ Ioo l r, 0 < g s := by
  obtain ⟨i,hi⟩ := exists_nat_gt ((n-p)/L)
  obtain ⟨j,hj⟩ := exists_nat_gt ((p-n)/L)
  have left : n - i * L < p := by linarith [(div_lt_iff₀ hL).mp hi]
  have right : -(n + j * L) < -p := by linarith [(div_lt_iff₀ hL).mp hj]
  have n₁ : g (n - i * L) < 0 := by
    rw [(per.nat_mul i).sub_eq]
    exact neg
  have n₂ : g (- -(n + j * L)) < 0 := by rw [neg_neg,per.nat_mul j]; exact neg
  obtain ⟨l,lp,kl,hl⟩ := last_zero cg left n₁ pos
  obtain ⟨r,rp,kr,hr⟩ := last_zero (g:=fun s => g (-s)) (cg.comp continuous_neg)
    right n₂ (by simpa using pos)
  refine ⟨l,-r,by linarith,kl,kr,?_⟩
  intro s hs
  rcases lt_trichotomy s p with h|h|h
  · exact hl s ⟨hs.1,h⟩
  · rwa [h]
  simpa using hr (-s) ⟨by linarith [hs.2], by linarith⟩

theorem endpoint_slopes {k v w : ℝ → ℝ} {l r : ℝ}
    (lr : l < r) (dk : ∀ s, HasDerivAt k (v s) s) (dv : ∀ s, HasDerivAt v (w s) s)
    (kl : k l = 0) (kr : k r = 0) (kp : ∀ s ∈ Ioo l r, 0 < k s)
    (force : ∀ s ∈ Ioo l r, w s + 2 / 9 * k s ^ 3 ≤ 0) :
    0 < v l ∧ v r < 0 := by
  have cv := continuous_iff_continuousAt.mpr (fun s => (dv s).continuousAt)
  have ck := continuous_iff_continuousAt.mpr (fun s => (dk s).continuousAt)
  have av : AntitoneOn v (Icc l r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc l r) cv.continuousOn
      (fun s _ => (dv s).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro s hs
    rw [(dv s).deriv]
    linarith only [force s hs,pow_pos (kp s hs) 3]
  obtain ⟨s,ls,sr⟩ := exists_between lr
  have pos := kp s ⟨ls,sr⟩
  constructor
  · by_contra! bad
    have ak : AntitoneOn k (Icc l r) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc l r) ck.continuousOn
        (fun t _ => (dk t).differentiableAt.differentiableWithinAt)
      rw [interior_Icc]
      intro t ht
      rw [(dk t).deriv]
      exact (av (left_mem_Icc.mpr lr.le) (Ioo_subset_Icc_self ht) ht.1.le).trans bad
    linarith [ak (left_mem_Icc.mpr lr.le) ⟨ls.le,sr.le⟩ ls.le]
  by_contra! bad
  have mk : MonotoneOn k (Icc l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc l r) ck.continuousOn
      (fun t _ => (dk t).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro t ht
    rw [(dk t).deriv]
    exact bad.trans (av (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr lr.le) ht.2.le)
  linarith [mk ⟨ls.le,sr.le⟩ (right_mem_Icc.mpr lr.le) sr.le]

end ClosedSimilarity.BernoulliComparison
namespace ClosedSimilarity.PeriodicSupportProfile

theorem cubic_upper_pure {a b L : ℝ} (z : PeriodicSupportProfile a b L)
    (hL : 0 < L) (cap : ∀ s, z.k s * z.force s ≤ 5 / 18 * z.k s ^ 4)
    {n p : ℝ} (neg : z.k n < 0) (pos : 0 < z.k p) : b = 0 := by
  let H := fun s => z.k s ^ 3 - z.force s
  have cf : Continuous z.force := (continuous_const.mul z.continuous_p).sub (continuous_const.mul z.continuous_q)
  have ch : Continuous H := (z.continuous_k.pow 3).sub cf
  have per : Function.Periodic H L := fun s => by simp only [H,force,z.periodic_p s,z.periodic_q s,z.periodic_k s]
  have align (s : ℝ) (_ : |z.k s| < 1) : 0 ≤ z.k s * H s := by
    dsimp only [H]
    linarith only [cap s, show 0 ≤ z.k s ^ 4 by positivity]
  have dh (s : ℝ) (ks : z.k s = 0) : deriv H s = b := by
    apply HasDerivAt.deriv
    apply (((z.dk s).pow 3).sub (((z.dp s).const_mul (-a)).sub ((z.dq s).const_mul b))).congr_deriv
    simp [ks]
  rcases lt_trichotomy b 0 with bn|bz|bp
  · exact (decreasing_force_obstruction (by norm_num : (0:ℝ)<1) hL z.continuous_k ch
      z.periodic_k per align (fun s ks _ => by rw [dh s ks]; exact bn) neg pos).elim
  · exact bz
  have al (s : ℝ) (h : |(-z.k) s| < 1) : 0 ≤ (-z.k) s * (-H) s := by
    simpa only [Pi.neg_apply,neg_mul_neg] using align s (by simpa only [Pi.neg_apply,abs_neg] using h)
  exfalso
  apply decreasing_force_obstruction (by norm_num : (0:ℝ)<1) hL z.continuous_k.neg ch.neg
    (fun t => congrArg Neg.neg (z.periodic_k t)) (fun t => congrArg Neg.neg (per t)) al
    (fun s ks _ => ?_) (l:=p) (p:=n) (neg_neg_of_pos pos) (neg_pos.mpr neg)
  rw [show deriv (-H) s = -deriv H s from deriv.fun_neg,dh s (neg_eq_zero.mp ks)]
  exact neg_neg_of_pos bp

end ClosedSimilarity.PeriodicSupportProfile
#print axioms ClosedSimilarity.PeriodicSupportProfile.cubic_upper_pure
