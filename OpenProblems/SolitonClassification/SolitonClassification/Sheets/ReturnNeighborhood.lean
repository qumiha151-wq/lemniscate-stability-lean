import SolitonClassification.Sheets.ReadFrame

/-! # Smooth return data on a common neighborhood of a circular or elliptic orbit -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
theorem return_near {σ t : ℝ} (h : Sign σ) (i : 0<t) (k : ℕ) :
    ∃ F, ∀ᶠ v in 𝓝 (launch σ t k), ReturnsAt F v := by
  let b := launch σ t k
  let q : Base → Family.Data Control := fun v => Family.constant v.1
  let x : Base → Family.Data Body := fun v => Family.constant v.2
  have a : sampler.Solves force3 arena ⊤ (q b ⊤) (x b ⊤)
      (modelPath σ t 1 0 (elapsedAt (2*k) t)) := seed_path h i _
  have c : ContDiff ℝ ∞ q := by unfold q;fun_prop
  have d : ContDiff ℝ ∞ x := by unfold x;fun_prop
  obtain ⟨N,S,_,r⟩ := a.averaging (a:=b) (q:=q) (x:=x) arena_open force3_cd
    (Eventually.of_forall fun _ => c.contDiffAt) (Eventually.of_forall fun _ => d.contDiffAt)
  refine ⟨fun v => sectionAt 1 (S v),?_⟩
  filter_upwards [eventually_eventually_nhds.mpr r] with u a
  refine ⟨(sectionAt (E:=Body) 1).contDiff.contDiffAt.comp u a.self_of_nhds.1,N,?_⟩
  filter_upwards [a] with v l j m z p
  have y := p.unique (l.2 j m) arena_open force3_cd (right_mem_Icc.mpr zero_le_one)
  rwa [slice,clip_one] at y

theorem launch_c (σ t : ℝ) (k : ℕ) :
    ContinuousAt (fun r => launch σ r k) t := by
  have i := (time_diff k t).continuousAt
  unfold launch Cycles.center Cycles.start
  fun_prop

theorem linear_c {F : MapFamily} {v : Base} (s : ContDiffAt ℝ ∞ F v)
    {f : Base → Body} (c : ContinuousAt f v) :
    ContinuousAt (fun b => linearPart F b ⊤ (f b)) v := by
  have u := (s.continuousAt_fderiv (by simp)).clm_apply
    ((continuousAt_const (y:=(0:Control))).prodMk_nhds c)
  exact u.eval continuousAt_const

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.return_near
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.linear_c
