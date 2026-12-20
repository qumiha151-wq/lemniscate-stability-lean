import LengthGrowth.Inflections.SimpleMirror
import LengthGrowth.ActualFlow.SmoothOutcome

/-! # Zeros of the actual curvature after dilation and removal of tangential velocity -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join

theorem SixSimple.change {f Z : ℝ → ℝ} (d : SixSimple f)
    (u : ∀ x, HasDerivAt Z (deriv Z x) x) (p : ∀ x, 0 < deriv Z x)
    (e : ∀ x, Z (x+4) = Z x+4) {c : ℝ} (i : c ≠ 0) :
    SixSimple (fun x => c*f (Z x)) := by
  have m := strictMono_of_deriv_pos p
  have v (x) : c*f (Z x) = 0 ↔ f (Z x) = 0 := by simp [i]
  constructor
  · intro a
    have b : BijOn Z (zeros (fun x => c*f (Z x)) a 4) (zeros f (Z a) 4) := by
      refine ⟨?_,fun _ _ _ _ q => m.injective q,?_⟩
      · rintro x ⟨⟨l,r⟩,k⟩
        exact ⟨⟨m.monotone l,(m r).trans_eq (e a)⟩,(v x).mp k⟩
      rintro y ⟨⟨l,r⟩,k⟩
      rw [← e] at r
      have g : Continuous Z := continuous_iff_continuousAt.mpr fun x => (u x).continuousAt
      obtain ⟨x,j,rfl⟩ := intermediate_value_Icc (show a ≤ a+4 by linarith) g.continuousOn
        (show y ∈ Icc (Z a) (Z (a+4)) from ⟨l,r.le⟩)
      exact ⟨x,⟨⟨j.1,m.lt_iff_lt.mp r⟩,(v x).mpr k⟩,rfl⟩
    exact b.ncard_eq.trans (d.1 _)
  intro x j
  have w := d.2 (Z x) ((v x).mp j)
  have k := (differentiableAt_of_deriv_ne_zero w).hasDerivAt
  exact ((k.comp x (u x)).const_mul c).deriv.symm ▸ mul_ne_zero i (mul_ne_zero w (p x).ne')

theorem material_six {R ω₀ t : ℝ} {l : ℝ → ℝ} {W : LoopData} {Q Z : ℝ → ℝ → ℝ}
    (h : UnitFlow R ω₀ l W Q) (hl : Labels Z) (p : 0 ≤ t)
    (s : Single (W (loopClock t) 0) (W (loopClock t) 1) 1) :
    SixSimple (relabel (physK W) Z t) :=
  (loop_six h (loopClock_pos p).le s).change (hl.derivative p) (hl.pos _ p) (hl.shift _ p)
    (inv_ne_zero (loopScale_pos t).ne')

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.SixSimple.change
#print axioms LengthGrowth.Inflections.material_six
