import SolitonClassification.MaterialShortening

noncomputable section
open Set Filter SignType
open scoped Topology
namespace ClosedSimilarity.PeriodicSupportProfile
open RadialTurns

private theorem joint_simple {a L:ℝ} (z:PeriodicSupportProfile a 0 L) (len:0<L) {t:ℝ}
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

/-- If the product is nonnegative at small curvature, every joint zero of
curvature and force is a simple, centered inflection of a pure profile. -/
theorem aligned_joint_center {a L ε:ℝ} (z:PeriodicSupportProfile a 0 L)
    (ha:0<a) (hL:0<L) (pos:0<ε) (align:∀s,|z.k s|<ε→0≤z.k s*z.force s)
    {t:ℝ} (hk:z.k t=0) (hf:z.force t=0) : z.v t≠0 ∧ z.p t=0 ∧ z.q t=0 := by
  have hp:z.p t=0:=by
    change -a*z.p t-0*z.q t=0 at hf
    simp only [zero_mul,sub_zero] at hf
    exact (mul_eq_zero.mp hf).resolve_left (neg_ne_zero.mpr ha.ne')
  have nv:=joint_simple z hL hk hp
  let H:=fun x=>z.force x+z.k x^3
  let D:=fun x=>a*z.k x*z.q x+3*z.k x^2*z.v x
  have dh (s:ℝ) : HasDerivAt H (D s) s := by
    apply ((((z.dp s).const_mul (-a)).sub ((z.dq s).const_mul 0)).add ((z.dk s).pow 3)).congr_deriv
    dsimp only [D];ring
  have dH:deriv H=D:=funext (fun s=>(dh s).deriv)
  have d₀:deriv H t=0:=by rw [dH];simp [D,hk]
  have d₂:deriv (deriv H) t=a*z.v t*z.q t:=by
    rw [dH]
    apply HasDerivAt.deriv
    apply ((((z.dk t).const_mul a).mul (z.dq t)).add ((((z.dk t).pow 2).const_mul 3).mul (z.dv t))).congr_deriv
    simp [hk]
  have hz:H t=0:=by simp [H,hk,hf]
  have band:∀ᶠ s in 𝓝 t, |z.k s|<ε:=z.continuous_k.abs.continuousAt.eventually_lt continuousAt_const
    (by simpa only [hk,abs_zero] using pos)
  have plus (s:ℝ) (ks:0<z.k s) (small:|z.k s|<ε) : 0<H s :=
    add_pos_of_nonneg_of_pos (nonneg_of_mul_nonneg_right (align s small) ks) (pow_pos ks 3)
  have minus (s:ℝ) (ks:z.k s<0) (small:|z.k s|<ε) : H s<0 :=
    add_neg_of_nonpos_of_neg (nonpos_of_mul_nonneg_right (align s small) ks) (Odd.pow_neg (by decide : Odd 3) ks)
  have forceFlat:deriv (deriv H) t=0 := by
    rcases lt_or_gt_of_ne nv with n|p
    · have ds:=eventually_nhdsWithin_sign_eq_of_deriv_neg (f:=z.k) (by rwa [(z.dk t).deriv]) hk
      have passage:NegativePassage H t:=by
        refine ⟨hz,?_,?_⟩
        · filter_upwards [nhdsWithin_le_nhds ds,nhdsWithin_le_nhds band,self_mem_nhdsWithin] with s hs small lt
          change s<t at lt
          rw [sign_pos (sub_pos.mpr lt)] at hs
          exact plus s (sign_eq_one_iff.mp hs) small
        · filter_upwards [nhdsWithin_le_nhds ds,nhdsWithin_le_nhds band,self_mem_nhdsWithin] with s hs small lt
          change t<s at lt
          rw [sign_neg (sub_neg.mpr lt)] at hs
          exact minus s (sign_eq_neg_one_iff.mp hs) small
      exact passage.second_zero d₀ (dh t).continuousAt
    · have ds:=eventually_nhdsWithin_sign_eq_of_deriv_pos (f:=z.k) (by rwa [(z.dk t).deriv]) hk
      have passage:PositivePassage H t:=by
        refine ⟨hz,?_,?_⟩
        · filter_upwards [nhdsWithin_le_nhds ds,nhdsWithin_le_nhds band,self_mem_nhdsWithin] with s hs small lt
          change s<t at lt
          rw [sign_neg (sub_neg.mpr lt)] at hs
          exact minus s (sign_eq_neg_one_iff.mp hs) small
        · filter_upwards [nhdsWithin_le_nhds ds,nhdsWithin_le_nhds band,self_mem_nhdsWithin] with s hs small lt
          change t<s at lt
          rw [sign_pos (sub_pos.mpr lt)] at hs
          exact plus s (sign_eq_one_iff.mp hs) small
      exact passage.second_zero d₀ (dh t).continuousAt
  exact ⟨nv,hp,(mul_eq_zero.mp (d₂.symm.trans forceFlat)).resolve_left (mul_ne_zero ha.ne' nv)⟩

/-- Every sign-aligned noncircular closed profile is purely dilating and
has a simple curvature inflection at the dilation center. -/
theorem aligned_noncircle_center {a b L ε:ℝ} (z:PeriodicSupportProfile a b L)
    (ha:0<a) (hL:0<L) (pos:0<ε) (align:∀s,|z.k s|<ε→0≤z.k s*z.force s)
    (noncircle:¬∃K:ℝ,∀s,z.k s=K) :
    b=0 ∧ ∃t,z.k t=0 ∧ z.v t≠0 ∧ z.p t=0 ∧ z.q t=0 := by
  rcases z.aligned_inflections_classification ha hL pos align with b0|⟨K,_,_,κ,_⟩
  · subst b
    refine ⟨rfl,?_⟩
    obtain ⟨⟨l,kl⟩,⟨r,kr⟩⟩:=z.both_curvature_excursions ha hL noncircle
    have rms:=z.curvatureRMS_pos ha hL
    have cf:Continuous z.force:=(continuous_const.mul z.continuous_p).sub (continuous_const.mul z.continuous_q)
    have pf:Function.Periodic z.force L:=fun s=>by simp only [force,z.periodic_p s,z.periodic_q s]
    have root:∃s,z.k s=0 ∧ z.force s=0:=by
      by_contra! none
      exact decreasing_force_obstruction pos hL z.continuous_k cf z.periodic_k pf align
        (fun s ks fs=>(none s ks fs).elim) (l:=l) (p:=r) (by linarith) (by linarith)
    obtain ⟨t,kt,ft⟩:=root
    exact ⟨t,kt,z.aligned_joint_center ha hL pos align kt ft⟩
  · exact (noncircle ⟨K,κ⟩).elim

end ClosedSimilarity.PeriodicSupportProfile
#print axioms ClosedSimilarity.PeriodicSupportProfile.aligned_noncircle_center
