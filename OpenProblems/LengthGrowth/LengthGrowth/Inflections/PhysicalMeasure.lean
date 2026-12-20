import LengthGrowth.Inflections.EnclosingDisk

/-! # All-time bounded disk and weak circular distribution for an immersed free loop -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open LengthGrowth.Winding


variable {X Y θ K P S V : ℝ → ℝ → ℝ}

def CircularLimit (Z : ℝ → ℝ → ℂ) (V : ℝ → ℝ → ℝ) : Prop :=
  (∃ A : ℝ, 1 ≤ A ∧ ∀ t, 0 ≤ t → ∀ x, ‖Z t x/(dilation t:ℂ)‖ ≤ A) ∧
  ∀ f : ℂ → ℝ, Continuous f →
    Tendsto (fun t => mean (dilation t) (Z t) (V t) f) atTop (𝓝 (uniform f))

theorem physical_measure {b : ℝ} {L : ℝ → ℝ} (hb : 0 ≤ b)
    (hf : FreeLoop X Y θ K P S V)
    (hs : ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      ContDiffAt ℝ ∞ (Function.uncurry X) p ∧ ContDiffAt ℝ ∞ (Function.uncurry Y) p)
    (d : Distribution (fun t => loopScale (t+b)) L (Winding.position X Y) V) :
    CircularLimit (Winding.position X Y) V := by
  have z (t) (ht : 0 ≤ t) : Continuous (Winding.position X Y t) ∧ Function.Periodic (Winding.position X Y t) 4 := by
    have c := hf.smooth t ht
    have a := c.1.continuous
    have g := c.2.1.continuous
    refine ⟨by unfold Winding.position; fun_prop,fun x => ?_⟩
    unfold Winding.position
    rw [(hf.closed t ht).1 x,(hf.closed t ht).2 x]
  have c (q : ℝ × ℝ) (i : 0 ≤ q.1) : ContinuousAt (Function.uncurry (Winding.position X Y)) q :=
    (Complex.continuous_ofReal.continuousAt.comp (hs q i).1.continuousAt).add
      ((Complex.continuous_ofReal.continuousAt.comp (hs q i).2.continuousAt).mul continuousAt_const)
  have v (t) (ht : 0 ≤ t) : Continuous (V t) ∧ ∀ x, 0 < V t x := by
    refine ⟨?_,hf.immersed t ht⟩
    have i := hf.smooth t ht
    have x := i.1.continuous_deriv (by simp)
    have y := i.2.1.continuous_deriv (by simp)
    rw [← funext (hf.speed ht)]
    fun_prop
  obtain ⟨m,_,w⟩ := d.width
  have f := disk_bound (fun t _ => loopScale_pos (t+b)) (scale_ratio hb) z c d.origin w
  obtain ⟨A,a,g⟩ := f
  exact ⟨⟨A,a,g⟩,all_tests (fun t _ => loopScale_pos (t+b)) (scale_ratio hb)
    v (fun t ht => (z t ht).1) a g d.limiting⟩

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.physical_measure
