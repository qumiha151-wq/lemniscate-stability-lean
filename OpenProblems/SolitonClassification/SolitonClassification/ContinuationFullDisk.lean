import SolitonClassification.ContinuationOrbit
import SolitonClassification.ContinuationGerms

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set Filter Metric
open scoped Topology
namespace ClosedSimilarity.CurvatureContinuation
open MeromorphicCurvature RamifiedBounded RamifiedCurvature

theorem norm_root_unity {q:ℕ} (hq:0<q) {η:ℂ} (he:η^q=1) : ‖η‖=1 := by
  have p : ‖η‖^q=(1:ℝ)^q := by rw [←norm_pow,he,norm_one,one_pow]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hq.ne').mp p

theorem deck_on_punctured_disk {q:ℕ} (hq:0<q) {r:ℝ} (hr:0<r) {f:ℂ→ℂ}
    (nf:∀w∈puncturedDisk r,MeromorphicNFAt f w) {η:ℂ} (he:η^q=1)
    (deck:(fun w=>f (η*w))=ᶠ[𝓝[≠] 0] f) :
    ∀w∈puncturedDisk r,f (η*w)=f w := by
  have one := norm_root_unity hq he
  have nz : η≠0 := norm_pos_iff.mp (one ▸ zero_lt_one)
  have comp (w:ℂ) (hw:w∈puncturedDisk r) : MeromorphicNFAt (fun z=>f (η*z)) w := by
    have hnorm : ‖η*w‖<r := by simpa [norm_mul,one] using hw.2
    exact (nf _ ⟨mul_ne_zero nz hw.1,hnorm⟩).comp_analyticAt (g:=fun z:ℂ=>η*z) (by fun_prop)
  have small : ∀ᶠ w in 𝓝[≠] (0:ℂ),w∈puncturedDisk r := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds (0:ℂ) hr),
      eventually_mem_nhdsWithin] with w hw nw
    exact ⟨nw,by simpa only [mem_ball,dist_zero_right] using hw⟩
  have germs : ∀ᶠ w in 𝓝[≠] (0:ℂ),(fun z=>f (η*z))=ᶠ[𝓝 w] f :=
    eventually_nhdsNE_eventually_nhds_iff.mpr deck
  obtain ⟨w,mem,gw⟩ := (small.and germs).exists
  exact punctured_identity mem comp nf (gw.filter_mono nhdsWithin_le_nhds)

/-- A finite power chart for one monodromy orbit over a punctured ordinary
disk. The source radius is in w, so the common base radius is rᵠ. -/
structure PowerSheet (A:GermFamily) (a b:ℝ) (x:ℂ) (R:ℝ) where
  q : ℕ
  qpos : 0<q
  r : ℝ
  rpos : 0<r
  radius : r^q=R
  value : ℂ→ℂ
  ordinary : ∀w:ℂ,w≠0 → ‖w‖<r → ∃k:ℂ→ℂ,A.admits (x+w^q) k ∧
    (value=ᶠ[𝓝 w] fun z=>k (x+z^q)) ∧ ordinaryResidual a b k=ᶠ[𝓝[≠] (x+w^q)] fun _=>0

theorem PowerSheet.cover_normal {A a b x R} (S:PowerSheet A a b x R)
    (w:ℂ) (hw:w∈puncturedDisk S.r) : MeromorphicNFAt S.value w := by
  obtain ⟨k,ak,eq,_⟩ := S.ordinary w hw.1 hw.2
  exact (meromorphicNFAt_congr eq).mpr ((A.normal ak).comp_analyticAt
    (g:=fun z:ℂ=>x+z^S.q) (by fun_prop))

theorem PowerSheet.filled_germ {A a b x R} (S:PowerSheet A a b x R) (ap:0<a) :
    ∃G:ℂ→ℂ,MeromorphicAt G x ∧ S.value=ᶠ[𝓝[≠] 0] fun w=>G (x+w^S.q) := by
  apply isolated_finite_branch_descends S.qpos ap x S.value S.rpos
  intro w nw hw
  obtain ⟨k,ad,rep,law⟩ := S.ordinary w nw hw
  exact ⟨k,A.normal ad,rep,law⟩

/-- The representative furnished near the missing value propagates all
the way to the original outer radius of this sheet. -/
theorem PowerSheet.full_disk {A a b x R} (S:PowerSheet A a b x R) (ap:0<a) :
    ∃G:ℂ→ℂ, MeromorphicNFAt G x ∧
      (∀w∈puncturedDisk S.r,G (x+w^S.q)=S.value w) ∧
      ∀y∈ball x R,y≠x → A.admits y G := by
  obtain ⟨K,mK,near⟩ := S.filled_germ ap
  have allDeck {η:ℂ} (eη:η^S.q=1) := deck_on_punctured_disk S.qpos S.rpos
    S.cover_normal eη (deck_germ_of_descent S.qpos near eη)
  let H (s:ℂ) := S.value (rootSection S.q (s-x))
  have lift (w:ℂ) (hw:w∈puncturedDisk S.r) : H (x+w^S.q)=S.value w := by
    let η:=rootSection S.q (w^S.q)/w
    have eη : η^S.q=1 := by
      dsimp [η]
      rw [div_pow,root_pow S.qpos,div_self (pow_ne_zero _ hw.1)]
    simpa only [H,add_sub_cancel_left,η,div_mul_cancel₀ _ hw.1] using allDeck eη w hw
  have clock : Tendsto (fun s:ℂ=>rootSection S.q (s-x)) (𝓝[≠] x) (𝓝[≠] 0) := by
    have tc : Tendsto (fun s:ℂ=>s-x) (𝓝 x) (𝓝 0) := by
      simpa only [sub_self] using (show ContinuousAt (fun s:ℂ=>s-x) x by fun_prop).tendsto
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨((root_tends_zero S.qpos).comp tc).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with z nz
    intro zero
    exact sub_ne_zero.mpr nz ((root_pow S.qpos (z-x)).symm.trans (by rw [zero,zero_pow S.qpos.ne']))
  have mH : MeromorphicAt H x := mK.congr (by
    filter_upwards [clock.eventually near] with s eq
    change K s=S.value (rootSection S.q (s-x))
    simpa only [root_pow S.qpos,add_sub_cancel] using eq.symm)
  let G:=toMeromorphicNFAt H x
  have eqG (y:ℂ) (ny:y≠x) : H y=G y := mH.eqOn_compl_singleton_toMeromorphicNFAt ny
  have rep (w:ℂ) (hw:w∈puncturedDisk S.r) : G (x+w^S.q)=S.value w := by
    rw [←eqG _ (by simpa using pow_ne_zero S.q hw.1)]
    exact lift w hw
  refine ⟨G,meromorphicNFAt_toMeromorphicNFAt,rep,?_⟩
  intro y hy ny
  let w:=rootSection S.q (y-x)
  have proj : x+w^S.q=y := by dsimp [w];rw [root_pow S.qpos];ring
  have nw : w≠0 := by
    intro zero
    exact ny (by rw [←proj,zero,zero_pow S.qpos.ne',add_zero])
  have small : ‖w‖<S.r := by
    apply (pow_lt_pow_iff_left₀ (norm_nonneg _) S.rpos.le S.qpos.ne').mp
    rw [←norm_pow,show w^S.q=y-x from root_pow S.qpos _,S.radius]
    simpa only [mem_ball,dist_eq_norm] using hy
  obtain ⟨k,ad,ek,_⟩ := S.ordinary w nw small
  let P (z:ℂ) := x+z^S.q
  have ds : HasStrictDerivAt P (speed S.q w) w := by
    simpa [P,speed] using (hasStrictDerivAt_pow S.q w).const_add x
  have op := ds.map_nhds_eq (speed_ne S.qpos nw)
  have all : ∀ᶠ v in 𝓝 w, v∈puncturedDisk S.r := by
    filter_upwards [eventually_ne_nhds nw,continuous_norm.continuousAt.eventually_lt_const small]
      with v a d using ⟨a,d⟩
  have same : k=ᶠ[𝓝 (P w)] G := by
    rw [←op]
    change ∀ᶠ z in 𝓝 w,k (x+z^S.q)=G (x+z^S.q)
    filter_upwards [all,ek] with z hz e
    exact e.symm.trans (rep z hz).symm
  rw [←proj]
  exact A.congr ad same

#print axioms PowerSheet.full_disk
end ClosedSimilarity.CurvatureContinuation
