import SolitonClassification.Cycles.EllipseMotion

/-! # A differentiable family of true endpoints for every high sampling frequency -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

abbrev MapFamily := Base → Family.Data Body

def Evaluates (F : MapFamily) (b : Base) := ∃ m : ℕ, ∀ᶠ v in 𝓝 b,
  ∀ j : Index, (m:Index)≤j → ∀ z, sampler.Solves force3 arena j v.1 v.2 z → z 1=F v j

def ReturnsAt (F : MapFamily) (b : Base) := ContDiffAt ℝ ∞ F b ∧ Evaluates F b

def launch (σ t : ℝ) (k : ℕ) : Base := (center (elapsedAt (2*k) t),start σ t 1)

theorem maps {σ t : ℝ} (h : Sign σ) (i : 0<t) (k : ℕ) :
    ∃ F, ReturnsAt F (launch σ t k) := by
  let b := launch σ t k
  let q : Base → Family.Data Control := fun v => Family.constant v.1
  let x : Base → Family.Data Body := fun v => Family.constant v.2
  have a : sampler.Solves force3 arena ⊤ (q b ⊤) (x b ⊤)
      (modelPath σ t 1 0 (elapsedAt (2*k) t)) := seed_path h i _
  have c : ContDiff ℝ ∞ q := by unfold q;fun_prop
  have d : ContDiff ℝ ∞ x := by unfold x;fun_prop
  obtain ⟨N,S,_,r⟩ := a.averaging (a:=b) (q:=q) (x:=x) arena_open force3_cd
    (Eventually.of_forall fun _ => c.contDiffAt) (Eventually.of_forall fun _ => d.contDiffAt)
  refine ⟨fun v => sectionAt 1 (S v), (sectionAt (E:=Body) 1).contDiff.contDiffAt.comp b
    r.self_of_nhds.1,N,?_⟩
  filter_upwards [r] with v l j m z p
  have y := p.unique (l.2 j m) arena_open force3_cd (right_mem_Icc.mpr zero_le_one)
  rwa [slice,clip_one] at y

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.maps
