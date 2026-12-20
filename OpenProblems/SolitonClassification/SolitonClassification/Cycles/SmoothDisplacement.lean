import SolitonClassification.Cycles.BlownPath

/-! # A smooth divided endpoint, including the zero-duration fiber -/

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
namespace Discrete

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace E]
    {F : P × E → V} {U : Set (P × E)} {b : Sampler V E}
    {p : P} {x : E}

def Gives (b : Sampler V E) (F : P × E → V) (U : Set (P × E))
    (H : Start P E → E) (w : Start P E) :=
  ∃ z, ScaledPath b F U w z ∧ z 1=H w

structure LocalStep (b : Sampler V E) (F : P × E → V) (U : Set (P × E))
    (p : P) (x : E) (H : Start P E → E) : Prop where
  smooth : ContDiffAt ℝ ∞ H ((0,p),x)
  solves : ∀ᶠ w in 𝓝 (((0,p),x) : Start P E), Gives b F U H w
  slice : (fun y => H ((0,p),y)) =ᶠ[𝓝 x] fun y => frozen b (F (p,y)) 1

theorem local_step [CompleteSpace P] (b : Sampler V E) (i : IsOpen U)
    (s : ContDiffOn ℝ ∞ F U) (e : (p,x)∈U) :
    ∃ H, LocalStep b F U p x H := by
  let a : Start P E := ((0,p),x)
  let q (w : Start P E) : Family.Data (Start P E) := Family.constant w
  let z (_ : Start P E) : Family.Data E := Family.constant (0:E)
  have v : b.Solves (F ∘ inflate) (inflate ⁻¹' U) ⊤ (q a ⊤) (z a ⊤)
      (frozen b (F (p,x))) := frozen_solves b F e
  have d : IsOpen (inflate (E:=E) ⁻¹' U) := i.preimage inflate_smooth.continuous
  have c := s.comp (inflate_smooth.contDiffOn (s:=inflate ⁻¹' U)) (fun _ h => h)
  have l : ContDiff ℝ ∞ q := by unfold q;fun_prop
  obtain ⟨_,S,_,m⟩ := v.averaging (a:=a) (q:=q) (x:=z) d c
    (Eventually.of_forall fun _ => l.contDiffAt) (Eventually.of_forall fun _ =>
      contDiffAt_const)
  refine ⟨fun w => S w (⊤,1), (ContinuousMap.evalCLM ℝ ((⊤,1):Domain) : Family.Path E →L[ℝ] E).contDiff.contDiffAt.comp
    a m.self_of_nhds.1,?_,?_⟩
  · filter_upwards [m] with w y
    exact ⟨Family.slice (S w) ⊤,y.2 ⊤ le_top,by rw [slice,clip_one]⟩
  have r : Tendsto (fun y => (((0,p),y):Start P E)) (𝓝 x) (𝓝 a) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have t : Tendsto (fun y => (p,y)) (𝓝 x) (𝓝 (p,x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [r.eventually m,t.eventually (i.mem_nhds e)] with y k o
  have g : ScaledPath b F U ((0,p),y) (slice (S ((0,p),y)) ⊤) := k.2 ⊤ le_top
  unfold ScaledPath at g
  have j := g.unique (frozen_solves b F o) d c (right_mem_Icc.mpr zero_le_one)
  rwa [slice,clip_one] at j

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.local_step
