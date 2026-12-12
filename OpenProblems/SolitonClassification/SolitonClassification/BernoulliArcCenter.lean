import SolitonClassification.BernoulliArcEndpoints

noncomputable section
open Set Filter SignType
open scoped Topology
namespace ClosedSimilarity.PeriodicSupportProfile

theorem cubic_upper_center {a L : ℝ} (z : PeriodicSupportProfile a 0 L)
    (ha : 0 < a) (cap : ∀ s, z.k s * z.force s ≤ 5 / 18 * z.k s ^ 4)
    {t : ℝ} (hk : z.k t = 0) (nv : z.v t ≠ 0) : z.p t = 0 ∧ z.q t = 0 := by
  let H := fun x => z.k x ^ 3 - z.force x
  let D := fun x => 3 * z.k x ^ 2 * z.v x - a * z.k x * z.q x
  have dh (s : ℝ) : HasDerivAt H (D s) s := by
    apply (((z.dk s).pow 3).sub (((z.dp s).const_mul (-a)).sub ((z.dq s).const_mul 0))).congr_deriv
    dsimp only [D]; ring
  have prod (s : ℝ) : 13 / 18 * z.k s ^ 4 ≤ z.k s * H s := by
    dsimp only [H]
    linarith only [cap s]
  have localmin : IsLocalMin (fun s => z.k s * H s) t := by
    apply Eventually.of_forall
    intro s
    change z.k t * H t ≤ z.k s * H s
    rw [hk, zero_mul]
    exact (show 0 ≤ 13 / 18 * z.k s ^ 4 by positivity).trans (prod s)
  have hz : H t = 0 := by
    have der := localmin.hasDerivAt_eq_zero ((z.dk t).mul (dh t))
    rw [hk,zero_mul,add_zero] at der
    exact (mul_eq_zero.mp der).resolve_left nv
  have hp : z.p t = 0 := by
    simp [H,force,hk] at hz
    exact hz.resolve_left ha.ne'
  have dH : deriv H = D := funext (fun s => (dh s).deriv)
  have d₀ : deriv H t = 0 := by rw [dH]; simp [D,hk]
  have d₂ : deriv (deriv H) t = -(a*z.v t)*z.q t := by
    rw [dH]
    apply HasDerivAt.deriv
    apply (((((z.dk t).pow 2).const_mul 3).mul (z.dv t)).sub (((z.dk t).const_mul a).mul (z.dq t))).congr_deriv
    simp [hk]
  have plus (s : ℝ) (ks : 0 < z.k s) : 0 < H s :=
    pos_of_mul_pos_right ((show 0 < 13 / 18 * z.k s ^ 4 by positivity).trans_le (prod s)) ks.le
  have minus (s : ℝ) (ks : z.k s < 0) : H s < 0 := by
    have nz := ks.ne
    have pp : 0 < z.k s * H s := (show 0 < 13 / 18 * z.k s ^ 4 by positivity).trans_le (prod s)
    by_contra! bad
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg ks.le bad)) pp
  have forceFlat:deriv (deriv H) t=0 := by
    rcases lt_or_gt_of_ne nv with n|p
    · have ds:=eventually_nhdsWithin_sign_eq_of_deriv_neg (f:=z.k) (by rwa [(z.dk t).deriv]) hk
      have passage:NegativePassage H t:=by
        refine ⟨hz,?_,?_⟩
        · filter_upwards [nhdsWithin_le_nhds ds,self_mem_nhdsWithin] with s hs lt
          change s<t at lt
          rw [sign_pos (sub_pos.mpr lt)] at hs
          exact plus s (sign_eq_one_iff.mp hs)
        · filter_upwards [nhdsWithin_le_nhds ds,self_mem_nhdsWithin] with s hs lt
          change t<s at lt
          rw [sign_neg (sub_neg.mpr lt)] at hs
          exact minus s (sign_eq_neg_one_iff.mp hs)
      exact passage.second_zero d₀ (dh t).continuousAt
    · have ds:=eventually_nhdsWithin_sign_eq_of_deriv_pos (f:=z.k) (by rwa [(z.dk t).deriv]) hk
      have passage:PositivePassage H t:=by
        refine ⟨hz,?_,?_⟩
        · filter_upwards [nhdsWithin_le_nhds ds,self_mem_nhdsWithin] with s hs lt
          change s<t at lt
          rw [sign_neg (sub_neg.mpr lt)] at hs
          exact minus s (sign_eq_neg_one_iff.mp hs)
        · filter_upwards [nhdsWithin_le_nhds ds,self_mem_nhdsWithin] with s hs lt
          change t<s at lt
          rw [sign_pos (sub_pos.mpr lt)] at hs
          exact plus s (sign_eq_one_iff.mp hs)
      exact passage.second_zero d₀ (dh t).continuousAt
  exact ⟨hp,(mul_eq_zero.mp (d₂.symm.trans forceFlat)).resolve_left (neg_ne_zero.mpr (mul_ne_zero ha.ne' nv))⟩



private theorem constant_segment {f : ℝ → ℝ} {l r s d : ℝ} (df : HasDerivAt f d s)
    (zero : ∀ t ∈ Ioo l r, f t = 0) (hs : s ∈ Ioo l r) : d = 0 := by
  apply df.unique
  apply (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  exact zero t ht

theorem cubic_segment_endpoint {a L l r : ℝ} (z : PeriodicSupportProfile a 0 L)
    (lr : l < r) (kl : z.k l = 0) (kp : ∀ s ∈ Ioo l r, 0 < z.k s)
    (cubic : ∀ s ∈ Ioo l r, z.force s = 5/18 * z.k s ^ 3) :
    z.v l ^ 2 = 6 * a / 5 := by
  let D := fun s => z.force s - 5/18 * z.k s ^ 3
  let E := fun s => a * z.q s - 5/6 * z.k s * z.v s
  let A := fun s => z.v s ^ 2 + z.k s ^ 4 / 9 - 6*a/5
  have dD (s : ℝ) : HasDerivAt D (z.k s * E s) s := by
    apply ((((z.dp s).const_mul (-a)).sub ((z.dq s).const_mul 0)).sub
      (((z.dk s).pow 3).const_mul (5/18))).congr_deriv
    simp only [E]; ring
  have dE (s : ℝ) : HasDerivAt E (-(5/6)*A s - (11/6)*z.k s*D s) s := by
    apply (((z.dq s).const_mul a).sub (((z.dk s).const_mul (5/6)).mul (z.dv s))).congr_deriv
    simp only [A,D,force]; ring
  have Dz (s : ℝ) (hs : s ∈ Ioo l r) : D s = 0 := sub_eq_zero.mpr (cubic s hs)
  have Ez (s : ℝ) (hs : s ∈ Ioo l r) : E s = 0 :=
    (mul_eq_zero.mp (constant_segment (dD s) Dz hs)).resolve_left (kp s hs).ne'
  have Az (s : ℝ) (hs : s ∈ Ioo l r) : A s = 0 := by
    have h := constant_segment (dE s) Ez hs
    rw [Dz s hs] at h
    linarith
  have ca : Continuous A :=
    ((z.continuous_v.pow 2).add ((z.continuous_k.pow 4).div_const 9)).sub continuous_const
  have eq := (isClosed_eq ca (continuous_const (y := (0:ℝ)))).closure_subset_iff.mpr
    (show Ioo l r ⊆ {t | A t = 0} from fun _ h => Az _ h)
  rw [closure_Ioo lr.ne] at eq
  have hl : A l = 0 := eq (left_mem_Icc.mpr lr.le)
  simpa [A,kl,sub_eq_zero] using hl

end ClosedSimilarity.PeriodicSupportProfile
#print axioms ClosedSimilarity.PeriodicSupportProfile.cubic_upper_center
