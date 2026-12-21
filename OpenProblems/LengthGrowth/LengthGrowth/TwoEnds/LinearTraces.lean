import LengthGrowth.TwoEnds.SignedWeights
import LengthGrowth.ActualFlow.JoinInitial

/-! # Bounded initial and later traces for arbitrary normed input spaces -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Join Corrector
open Real
open LengthGrowth.Inflections
namespace Closing

variable {a : Profile} {m l R D C : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

variable {w η A B M N : ℝ} {ψ φ : ℝ → ℝ}

theorem linear_traces {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (hC : 0 ≤ C) (S : X →L[ℝ] Fields)
    (he : ∀ g, Estimate (S g) (C * ‖g‖)) :
    ∃ U : ℝ → X →L[ℝ] (Fin 3 → H), (∀ t, ‖U t‖ ≤ C) ∧
      ∀ g, Continuous (fun t => U t g) ∧
        (∀ᵐ t ∂half, ∀ i : Fin 3,
          U t g i = (S g).1 (Fin.castLE (by decide : 3 ≤ 5) i) t) := by
  unfold Estimate at he
  choose W hc ha hb using he
  let T (t : ℝ) : X →ₗ[ℝ] (Fin 3 → H) := {
    toFun := fun g => W g (max t 0)
    map_add' := by
      intro f g
      refine trace_unique (hc (f+g)) ((hc f).add (hc g)) ?_ (le_max_right t 0)
      filter_upwards [ha (f+g),ha f,ha g,
        ae_all_iff.mpr fun i : Fin 5 => Lp.coeFn_add ((S f).1 i) ((S g).1 i)]
        with s hs hf hg he
      funext i
      rw [Pi.add_apply,Pi.add_apply,hs i,hf i,hg i,map_add,Prod.fst_add,Pi.add_apply,
        he,Pi.add_apply]
    map_smul' := by
      intro r f
      change W (r • f) (max t 0) = r • W f (max t 0)
      refine trace_unique (hc (r • f)) ((continuous_const (y:=r)).smul (hc f))
        ?_ (le_max_right t 0)
      filter_upwards [ha (r • f),ha f,
        ae_all_iff.mpr fun i : Fin 5 => Lp.coeFn_smul r ((S f).1 i)]
        with s hs hf he
      funext i
      change W (r • f) s i = r • W f s i
      rw [hs i,hf i,map_smul]
      exact he (Fin.castLE (by decide : 3 ≤ 5) i) }
  have hn (t : ℝ) (g : X) : ‖T t g‖ ≤ C * ‖g‖ :=
    le_trans (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      (hb g (max t 0) 0)
  refine ⟨fun t => (T t).mkContinuous C (hn t),
    fun t => (T t).mkContinuous_norm_le hC (hn t), fun g => ?_⟩
  refine ⟨(hc g).comp (continuous_id.max continuous_const),?_⟩
  filter_upwards [ha g, half_pos] with t ht hp
  intro i
  change W g (max t 0) i = _
  rw [max_eq_left hp.le,ht i]

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.linear_traces
