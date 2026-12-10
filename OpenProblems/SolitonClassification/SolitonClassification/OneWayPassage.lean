import SolitonClassification.ForceSignPassage
import Mathlib.Algebra.Ring.Periodic

noncomputable section
open Filter Set SignType
open scoped Topology
namespace ClosedSimilarity

/-- A periodic function taking both signs cannot pass downwards through all
its roots. The last root before a positive value yields a contradiction. -/
theorem no_one_way_periodic {g:ℝ→ℝ} {L:ℝ} (c:Continuous g) (hL:0<L)
    (per:Function.Periodic g L) {l p:ℝ} (hn:g l<0) (hp:0<g p)
    (down:∀t,g t=0→∀ᶠ x in 𝓝[>] t,g x<0) : False := by
  obtain ⟨j,hj⟩:=exists_nat_gt ((l-p)/L)
  have hr:l<p+(j:ℝ)*L := by
    have h: l-p<(j:ℝ)*L := (div_lt_iff₀ hL).mp hj
    linarith
  let r:=p+(j:ℝ)*L
  have gr:0<g r:=by simpa only [r,per.nat_mul j p] using hp
  have zeroBetween (u v:ℝ) (uv:u≤v) (lo:g u<0) (hi:0<g v) :
      ∃s∈Icc u v,g s=0 := by
    exact isPreconnected_Icc.intermediate_value (by exact left_mem_Icc.mpr uv)
      (by exact right_mem_Icc.mpr uv) c.continuousOn ⟨lo.le,hi.le⟩
  obtain ⟨j₀,hj₀,zj⟩:=zeroBetween l r hr.le hn gr
  let Z:=Icc l r ∩ g ⁻¹' ({0}:Set ℝ)
  have compact:IsCompact Z:=isCompact_Icc.inter_right (isClosed_singleton.preimage c)
  obtain ⟨t,ht,maximum⟩:=compact.exists_isMaxOn (f:=id) (show Z.Nonempty from ⟨j₀,hj₀,zj⟩)
    continuous_id.continuousOn
  have zt:g t=0:=ht.2
  have tr:t<r:=lt_of_le_of_ne ht.1.2 (fun h=>by rw [h] at zt;linarith)
  have right:∀ᶠ v in 𝓝[>] t,v<r := nhdsWithin_le_nhds (gt_mem_nhds tr)
  obtain ⟨v,⟨nv,vr⟩,tv⟩:=(((down t zt).and right).and self_mem_nhdsWithin).exists
  change t<v at tv
  obtain ⟨w,hw,zw⟩:=zeroBetween v r vr.le nv gr
  have wt:w≤t:=maximum (show w∈Z from ⟨⟨ht.1.1.trans (tv.le.trans hw.1),hw.2⟩,zw⟩)
  exact (not_lt_of_ge wt) (tv.trans_le hw.1)

/-- A cut-off permits the test sign to be prescribed only near zero
curvature. Every zero of this auxiliary scalar is a joint zero. -/
def signTest (ε:ℝ) (k f:ℝ→ℝ) (t:ℝ) := k t+max (ε-|k t|) 0*f t

theorem decreasing_force_obstruction {ε L:ℝ} {k f:ℝ→ℝ} (pos:0<ε) (per:0<L)
    (ck:Continuous k) (cf:Continuous f) (pk:Function.Periodic k L) (pf:Function.Periodic f L)
    (align:∀s,|k s|<ε→0≤k s*f s) (fall:∀s,k s=0→f s=0→deriv f s<0)
    {l p:ℝ} (lo:k l<0) (hi:0<k p) : False := by
  let G:=signTest ε k f
  have cg:Continuous G:=ck.add (((continuous_const.sub ck.abs).max continuous_const).mul cf)
  have gper:Function.Periodic G L:=fun s=>by simp only [G,signTest,pk s,pf s]
  have kp (s:ℝ) (h:0<k s) : 0<G s := by
    by_cases band:|k s|<ε
    · have n:=nonneg_of_mul_nonneg_right (align s band) h
      exact add_pos_of_pos_of_nonneg h (mul_nonneg (le_max_right ..) n)
    · simp [G,signTest,max_eq_right (sub_nonpos.mpr (le_of_not_gt band)),h]
  have kn (s:ℝ) (h:k s<0) : G s<0 := by
    by_cases band:|k s|<ε
    · have n:=nonpos_of_mul_nonneg_right (align s band) h
      exact add_neg_of_neg_of_nonpos h (mul_nonpos_of_nonneg_of_nonpos (le_max_right ..) n)
    · simp [G,signTest,max_eq_right (sub_nonpos.mpr (le_of_not_gt band)),h]
  apply no_one_way_periodic cg per gper (kn l lo) (kp p hi)
  intro t z
  have kt:k t=0:=by rcases lt_trichotomy (k t) 0 with h|h|h <;> first | exact h | linarith only [z,kn t h] | linarith only [z,kp t h]
  have ft:f t=0:=by
    change k t+max (ε-|k t|) 0*f t=0 at z
    simp only [kt,abs_zero,sub_zero,max_eq_left pos.le,zero_add] at z
    exact (mul_eq_zero.mp z).resolve_left pos.ne'
  have sign_eq:∀ᶠ s in 𝓝[>] t, sign (f s)=sign (t-s) :=
    nhdsWithin_le_nhds (eventually_nhdsWithin_sign_eq_of_deriv_neg (fall t kt ft) ft)
  have small:∀ᶠ s in 𝓝[>] t,|k s|<ε := nhdsWithin_le_nhds
    (ck.abs.continuousAt.eventually_lt continuousAt_const (by simpa only [kt,abs_zero] using pos))
  filter_upwards [sign_eq,small,self_mem_nhdsWithin] with s hs band gt
  change t<s at gt
  rw [sign_neg (sub_neg.mpr gt)] at hs
  have fs:f s<0:=(sign_eq_neg_one_iff.mp hs)
  have ks:k s≤0:=nonpos_of_mul_nonneg_left (align s band) fs
  have coefficient:0<max (ε-|k s|) 0:=(sub_pos.mpr band).trans_le (le_max_left ..)
  exact add_neg_of_nonpos_of_neg ks (mul_neg_of_pos_of_neg coefficient fs)

end ClosedSimilarity
#print axioms ClosedSimilarity.decreasing_force_obstruction
