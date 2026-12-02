import SolitonClassification.LogarithmicCurvatureBranch

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set Filter Function Metric
open scoped Topology Classical
namespace ClosedSimilarity.CurvatureContinuation
open MeromorphicCurvature RamifiedBounded

def LogCurvatureBranch.powerSheet {A a b x R} (L:LogCurvatureBranch A a b x R) (rp:0<R)
    (q:ℕ) (hq:0<q) (per:Periodic L.padded ((q:ℂ)*turn)) : PowerSheet A a b x R where
  q:=q
  qpos:=hq
  r:=R^((q:ℝ)⁻¹)
  rpos:=Real.rpow_pos_of_pos rp _
  radius:=Real.rpow_inv_natCast_pow rp.le hq.ne'
  value:=windingValue q L.padded
  ordinary w nw small := by
    let z:ℂ:=(q:ℂ)*Complex.log w
    have mem : z∈logDisk R := by
      change ‖Complex.exp ((q:ℂ)*Complex.log w)‖<R
      rw [Complex.exp_nat_mul,Complex.exp_log nw,norm_pow,←Real.rpow_inv_natCast_pow rp.le hq.ne']
      exact pow_lt_pow_left₀ small (norm_nonneg _) hq.ne'
    have atZ : x+Complex.exp z=x+w^q := by simp only [z,Complex.exp_nat_mul,Complex.exp_log nw]
    obtain ⟨g,ad,eq,ode⟩:=L.chart z mem
    rw [atZ] at ad ode
    refine ⟨g,ad,?_,ode⟩
    have scale : ContinuousAt (fun v:ℂ=>(q:ℂ)*v) (Complex.log w) := by fun_prop
    have chart := scale.tendsto.eventually ((L.padded_eq mem).trans eq)
    have opened : map Complex.exp (𝓝 (Complex.log w))=𝓝 w := by
      simpa only [Complex.exp_log nw] using (Complex.hasStrictDerivAt_exp (Complex.log w)).map_nhds_eq (Complex.exp_ne_zero (Complex.log w))
    rw [←opened]
    change ∀ᶠ v in 𝓝 (Complex.log w),windingValue q L.padded (Complex.exp v)=g (x+(Complex.exp v)^q)
    filter_upwards [chart] with v e
    simpa only [windingValue_exp per,Complex.exp_nat_mul] using e

/-- A repeated scalar germ after any two distinct nonnegative numbers of turns forces
a single normalized meromorphic value on the full base disk. -/
theorem LogCurvatureBranch.descends_of_repetition {A a b x R} (L:LogCurvatureBranch A a b x R)
    (ap:0<a) (rp:0<R) {z:ℂ} (hz:z∈logDisk R) {i j:ℕ} (lt:i<j)
    (coincide:(fun v:ℂ=>L.value (v+(i:ℂ)*turn))=ᶠ[𝓝 z] fun v=>L.value (v+(j:ℂ)*turn)) :
    ∃G:ℂ→ℂ,(∀y∈ball x R,MeromorphicNFAt G y) ∧
      (∀y∈ball x R,y≠x → A.admits y G) ∧
      ∀u∈logDisk R,L.value u=G (x+Complex.exp u) := by
  let q:=j-i
  have hq:0<q := Nat.sub_pos_of_lt lt
  have per:=L.padded_period (q:=q) (L.repeat_on_disk rp lt hz coincide)
  let S:=L.powerSheet rp q hq per
  obtain ⟨G,nf,rep,ordinary⟩:=S.full_disk ap
  refine ⟨G,fun y hy=>?_,ordinary,?_⟩
  · by_cases eq:y=x
    · exact eq ▸ nf
    · exact A.normal (ordinary y hy eq)
  · intro u hu
    let w:=Complex.exp (u/(q:ℂ))
    have nq:(q:ℂ)≠0 := Nat.cast_ne_zero.mpr hq.ne'
    have mul:(q:ℂ)*(u/(q:ℂ))=u := by field_simp
    have pw:w^q=Complex.exp u := by dsimp only [w];rw [←Complex.exp_nat_mul,mul]
    have small:‖w‖<S.r := by
      apply (pow_lt_pow_iff_left₀ (norm_nonneg _) S.rpos.le hq.ne').mp
      rw [←norm_pow,pw,show S.r^q=R from S.radius]
      exact hu
    have e:=rep w ⟨Complex.exp_ne_zero _,small⟩
    change G (x+w^q)=windingValue q L.padded (Complex.exp (u/(q:ℂ))) at e
    rw [pw,windingValue_anchor hq per,show L.padded u=L.value u from if_pos hu] at e
    exact e.symm

/-- The germ orbit consists of actual scalar normalized meromorphic germs. -/
def LogCurvatureBranch.turnGerms {A a b x R} (L:LogCurvatureBranch A a b x R) (z:ℂ) (n:ℕ) :
    Germ (𝓝 z) ℂ := Germ.ofFun (fun v:ℂ=>L.value (v+(n:ℂ)*turn))

theorem LogCurvatureBranch.descends_or_injective {A a b x R} (L:LogCurvatureBranch A a b x R)
    (ap:0<a) (rp:0<R) :
    (∃G:ℂ→ℂ,(∀y∈ball x R,MeromorphicNFAt G y) ∧
      (∀y∈ball x R,y≠x → A.admits y G) ∧ ∀u∈logDisk R,L.value u=G (x+Complex.exp u)) ∨
      ∀z∈logDisk R,Function.Injective (L.turnGerms z) := by
  classical
  by_cases sep:∀z∈logDisk R,Function.Injective (L.turnGerms z)
  · exact Or.inr sep
  · left
    push Not at sep
    obtain ⟨z,hz,neq⟩:=sep
    obtain ⟨i,j,same,diff⟩:=Function.not_injective_iff.mp neq
    rcases lt_or_gt_of_ne diff with lt|gt
    · exact L.descends_of_repetition ap rp hz lt (Germ.coe_eq.mp same)
    · exact L.descends_of_repetition ap rp hz gt (Germ.coe_eq.mp same.symm)

#print axioms LogCurvatureBranch.descends_or_injective
end ClosedSimilarity.CurvatureContinuation

