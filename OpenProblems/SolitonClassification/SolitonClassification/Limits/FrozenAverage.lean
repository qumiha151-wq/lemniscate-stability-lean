import SolitonClassification.Limits.RapidPhase

/-! # First averaging with no derivative assumption on the slowly varying observable -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Averaging
variable {ι : Type} {l : Filter ι} {θ : ι → ℝ → ℝ}

def Tracks (l : Filter ι) (θ : ι → ℝ → ℝ) (v : ι → ℝ → ℝ) (F : ℝ → Wave) :=
  ∀ x, Tendsto (fun p => v p.1 p.2-atPhase (F x) (θ p.1 p.2)) (l ×ˢ 𝓝 x) (𝓝 0)

theorem sample_tracks {f : ι → ℝ → Wave} {F : ℝ → Wave}
    (a : ∀ x, Tendsto (fun p => f p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (F x))) :
    Tracks l θ (fun n y => atPhase (f n y) (θ n y)) F :=
  fun x => sample_close (a x) _

theorem Rapid.flat (a : Rapid l θ)
    {f v : ι → ℝ → ℝ} {F : ℝ → Wave} {G : ℝ → ℝ}
    (d : ∀ n y, HasDerivAt (f n) (v n y) y) (b : Tracks l θ v F)
    (u : ∀ y, HasDerivAt G (avg (F y)) y) (c : Continuous (fun y => avg (F y))) (x : ℝ) :
    Flat l (fun n => f n-G) x := by
  obtain ⟨κ,w,i,j,k⟩ := a x
  refine ⟨fun n y => κ n*atPhase (prim (F x)) (θ n y),
    fun p => v p.1 p.2-avg (F p.2)-κ p.1*((atPhase (F x) (θ p.1 p.2)-avg (F x))*w p),
    fun y => small_sample (i.comp tendsto_fst) _ _,?_,?_⟩
  · filter_upwards [j] with p h
    exact ((d _ _).sub (u _)).sub (((prim_d _ _).comp _ h).const_mul _)
  have e := k.const_sub 1
  rw [sub_self] at e
  have s := ((b x).add (small_sample e (fun p => θ p.1 p.2) (F x))).add
    ((k.mul_const (avg (F x))).sub ((c.tendsto x).comp tendsto_snd))
  rw [one_mul,sub_self,zero_add,zero_add] at s
  exact s.congr fun p => by simp only [Function.comp_apply];ring

end Averaging

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Averaging.sample_tracks
#print axioms ClosedSimilarity.Limits.Selected.Averaging.Rapid.flat
