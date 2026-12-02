import SolitonClassification.LogarithmicCurvatureDescent
import SolitonClassification.RotatingWindingObstruction

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set Filter Function Metric
open scoped Topology Classical
namespace ClosedSimilarity.CurvatureContinuation
open MeromorphicCurvature RamifiedBounded

def LogCurvatureBranch.IsLifted {A a b x R} (L:LogCurvatureBranch A a b x R)
    {E:Type*} [TopologicalSpace E] {B:Set ℂ} (p:E→(Bᶜ:Set ℂ)) (v:E→ℂ) (start:E) : Prop :=
  ∃H:ℂ→E,∀z∈logDisk R,ContinuousAt H z ∧ Joined start (H z) ∧
    (p (H z):ℂ)=x+Complex.exp z ∧ L.value z=v (H z)

/-- Lift the logarithmic coordinate through the specified covering sheet and
read the value as a scalar branch, retaining the starting ordinary germ. -/
theorem attained_logarithmic_branch {E:Type*} [TopologicalSpace E] {B:Set ℂ} {p:E→(Bᶜ:Set ℂ)}
    (cov:IsCoveringMap p) (v:E→ℂ) (start:E) {a b:ℝ}
    (charts:∀e:E,Joined start e → ∃g:ℂ→ℂ,MeromorphicNFAt g (p e:ℂ) ∧
      (v=ᶠ[𝓝 e] fun u=>g (p u)) ∧ ordinaryResidual a b g=ᶠ[𝓝[≠] (p e:ℂ)] fun _=>0)
    {x y:ℂ} {R:ℝ} (rp:0<R) (free:∀s∈ball x R,s≠x → s∉B) (hy:y∈ball x R) (ny:y≠x)
    {f:ℂ→ℂ} (ad:(accessibleGerms p cov.continuous v start).admits y f) :
    ∃L:LogCurvatureBranch (accessibleGerms p cov.continuous v start) a b x R,
      (L.value=ᶠ[𝓝 (Complex.log (y-x))] fun u=>f (x+Complex.exp u)) ∧ L.IsLifted p v start := by
  obtain ⟨_,e,re,pe,rep⟩:=ad
  let D:=logDisk R
  have yn:y-x≠0:=sub_ne_zero.mpr ny
  have at0:Complex.log (y-x)∈D := by
    change ‖Complex.exp _‖<R
    rw [Complex.exp_log yn]
    exact mem_ball_iff_norm.mp hy
  let z₀:D:=⟨_,at0⟩
  let : ContractibleSpace D := (logDisk_convex rp).contractibleSpace ⟨_,at0⟩
  let : LocallyPathConnectedSpace D := (logDisk_open R).locallyPathConnectedSpace
  have image (t:D) : x+Complex.exp t∈Bᶜ := by
    refine free _ ?_ (by simp)
    change dist (x+Complex.exp t) x<R
    simpa only [dist_eq_norm,add_sub_cancel_left] using (show ‖Complex.exp (t:ℂ)‖<R from t.2)
  let inc : C(D,(Bᶜ:Set ℂ)) := ⟨fun t=>⟨x+Complex.exp t,image t⟩,by fun_prop⟩
  have basepoint : p e=inc z₀ := by
    apply Subtype.ext
    change (p e:ℂ)=x+Complex.exp (Complex.log (y-x))
    rw [pe,Complex.exp_log yn]
    ring
  obtain ⟨S,⟨initial,over⟩,_⟩:=cov.existsUnique_continuousMap_lifts inc z₀ e basepoint
  let H (z:ℂ) := if h:z∈D then S ⟨z,h⟩ else e
  have lv (t:D) : H t=S t := dif_pos t.2
  have base (t:ℂ) (ht:t∈D) : (p (H t):ℂ)=x+Complex.exp t := by
    rw [show H t=S ⟨t,ht⟩ from lv ⟨t,ht⟩]
    exact congrArg Subtype.val (congrFun over ⟨t,ht⟩)
  have cont (t:ℂ) (ht:t∈D) : ContinuousAt H t := by
    let w:D:=⟨t,ht⟩
    change Tendsto H (𝓝 (w:ℂ)) (𝓝 (H w))
    rw [←(logDisk_open R).isOpenEmbedding_subtypeVal.map_nhds_eq w,tendsto_map'_iff,lv]
    exact S.continuous.continuousAt.tendsto.congr' (Eventually.of_forall (fun u=>(lv u).symm))
  have reach (t:ℂ) (ht:t∈D): Joined start (H t) := by
    rw [show H t=S ⟨t,ht⟩ from lv ⟨t,ht⟩]
    apply re.trans
    rw [←initial]
    exact (PathConnectedSpace.joined z₀ (⟨t,ht⟩:D)).map S.continuous
  have transfer (t:ℂ) (ht:t∈D) {g:ℂ→ℂ} (localRep:v=ᶠ[𝓝 (H t)] fun u=>g (p u)) :
      (fun z=>v (H z))=ᶠ[𝓝 t] fun z=>g (x+Complex.exp z) := by
    filter_upwards [(cont t ht).tendsto.eventually localRep,(logDisk_open R).mem_nhds ht] with z ez hz
    simpa only [base z hz] using ez
  refine ⟨⟨fun z=>v (H z),?_⟩,?_,H,fun z hz=>⟨cont z hz,reach z hz,base z hz,rfl⟩⟩
  · intro t ht
    obtain ⟨g,nf,localRep,law⟩:=charts (H t) (reach t ht)
    refine ⟨g,⟨base t ht ▸ nf,H t,reach t ht,base t ht,localRep⟩,transfer t ht localRep,base t ht ▸ law⟩
  · exact transfer _ at0 (by simpa only [show H (Complex.log (y-x))=e from (lv z₀).trans initial] using rep)

/-- A repeated scalar germ produces a genuine finite power chart for the same starting germ. -/
theorem LogCurvatureBranch.realizes_power_sheet {A a b x R} (L:LogCurvatureBranch A a b x R)
    (rp:0<R) {y:ℂ} (hy:y∈ball x R) (ny:y≠x) {f:ℂ→ℂ}
    (atY:L.value=ᶠ[𝓝 (Complex.log (y-x))] fun u=>f (x+Complex.exp u))
    {z:ℂ} (hz:z∈logDisk R) {i j:ℕ} (lt:i<j) (same:L.turnGerms z i=L.turnGerms z j) :
    ∃S:PowerSheet A a b x R,∃w:ℂ,w∈puncturedDisk S.r ∧ x+w^S.q=y ∧
      S.value=ᶠ[𝓝 w] fun u=>f (x+u^S.q) := by
  let q:=j-i
  have hq:0<q := Nat.sub_pos_of_lt lt
  have per:=L.padded_period (q:=q) (L.repeat_on_disk rp lt hz (Germ.coe_eq.mp same))
  let S:=L.powerSheet rp q hq per
  let t:=Complex.log (y-x)
  let h:=t/(q:ℂ)
  let w:=Complex.exp h
  have nt:y-x≠0 := sub_ne_zero.mpr ny
  have et:Complex.exp t=y-x := Complex.exp_log nt
  have mt:t∈logDisk R := by change ‖Complex.exp t‖<R;rw [et];exact mem_ball_iff_norm.mp hy
  have nq:(q:ℂ)≠0 := Nat.cast_ne_zero.mpr hq.ne'
  have mul:(q:ℂ)*h=t := by dsimp [h];field_simp
  have pw:w^q=y-x := by dsimp only [w];rw [←Complex.exp_nat_mul,mul,et]
  have small:‖w‖<S.r := by
    apply (pow_lt_pow_iff_left₀ (norm_nonneg _) S.rpos.le hq.ne').mp
    rw [←norm_pow,pw,show S.r^q=R from S.radius]
    exact mem_ball_iff_norm.mp hy
  refine ⟨S,w,⟨Complex.exp_ne_zero _,small⟩,by change x+w^q=y;rw [pw];ring,?_⟩
  have opened : map Complex.exp (𝓝 h)=𝓝 w := (Complex.hasStrictDerivAt_exp h).map_nhds_eq (Complex.exp_ne_zero h)
  have cs : ContinuousAt (fun u:ℂ=>(q:ℂ)*u) h := by fun_prop
  have rep:(L.padded=ᶠ[𝓝 ((q:ℂ)*h)] fun u=>f (x+Complex.exp u)) := mul ▸ (L.padded_eq mt).trans atY
  rw [←opened]
  change ∀ᶠ u in 𝓝 h,windingValue q L.padded (Complex.exp u)=f (x+(Complex.exp u)^q)
  filter_upwards [cs.tendsto.eventually rep] with u e
  simpa only [windingValue_exp per,Complex.exp_nat_mul] using e

end ClosedSimilarity.CurvatureContinuation

