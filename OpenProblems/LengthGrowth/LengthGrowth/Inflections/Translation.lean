import LengthGrowth.Inflections.RelabelRoots

/-! # Restarting at an arbitrary positive physical time -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join

variable {X Y θ K P S V : ℝ → ℝ → ℝ}

def restart (b : ℝ) (f : ℝ → ℝ → ℝ) (t u : ℝ) := f (t+b) u

theorem later {b : ℝ} (d : 0 ≤ b) (h : FreeLoop X Y θ K P S V) :
    FreeLoop (restart b X) (restart b Y) (restart b θ) (restart b K)
      (restart b P) (restart b S) (restart b V) := by
  have v (t : ℝ) (ht : 0 ≤ t) := add_nonneg ht d
  refine ⟨fun t ht => h.closed _ (v t ht),fun t ht => h.zero_turn _ (v t ht),
    fun t ht => h.smooth _ (v t ht),fun t ht => h.immersed _ (v t ht),
    fun t ht => h.tangent _ (v t ht),fun t ht => h.curvature _ (v t ht),
    fun t ht => h.first _ (v t ht),fun t ht => h.second _ (v t ht),?_⟩
  intro t ht z
  obtain ⟨i,j⟩ := h.velocity _ (v t ht) z
  have g := (hasDerivAt_id' t).add_const b
  simpa only [restart, Function.comp_def, mul_one] using And.intro (i.comp t g) (j.comp t g)

theorem later_smooth {b : ℝ} (d : 0 < b)
    (h : ContDiffOn ℝ ∞ (Function.uncurry X) (Ioi (0:ℝ) ×ˢ (univ : Set ℝ))) :
    ∀ p : ℝ × ℝ, 0 ≤ p.1 → ContDiffAt ℝ ∞ (Function.uncurry (restart b X)) p := by
  intro p hp
  have v : (p.1+b,p.2) ∈ Ioi (0:ℝ) ×ˢ (univ : Set ℝ) :=
    ⟨add_pos_of_nonneg_of_pos hp d,mem_univ _⟩
  have g : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (q.1+b,q.2)) p := by fun_prop
  exact (h.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds v)).comp p g

theorem later_growth {R ω₀ b : ℝ} {l : ℝ → ℝ} {W : LoopData} {Q Z : ℝ → ℝ → ℝ}
    (h : UnitFlow R ω₀ l W Q) (hl : Labels Z)
    (hf : FreeLoop X Y θ K P S (relSpeed (physSpeed l) Z)) (d : 0 ≤ b) :
    Tendsto (fun t : ℝ => planeLength (restart b X t) (restart b Y t) /
      (t^((1:ℝ)/4) * Real.log t)) atTop (𝓝 (2*2^((1:ℝ)/4)*ω₀)) := by
  apply (h.asymptotic (Real.exp 2 + 2*b)).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have i := add_nonneg ht d
  change _ = planeLength (X (t+b)) (Y (t+b)) / _
  rw [hl.length hf i,physSpeed,loopScale_eq i,loopClock,
    show Real.exp 2 + 2*(t+b) = Real.exp 2 + 2*b + 2*t by ring]
  ring

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.later
#print axioms LengthGrowth.Inflections.later_smooth
#print axioms LengthGrowth.Inflections.later_growth
