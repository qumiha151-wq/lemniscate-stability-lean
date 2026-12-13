import LengthGrowth.ActualFlow.LoopChain

/-! Joint continuity of the reflected position, curvature and forcing.
For the latter two fields the reflection identity applies to every
spatial derivative on the whole real axis. -/

noncomputable section
open Set
namespace LengthGrowth.RotatingFront.Rows.Join

theorem loop_jet_joint {f : ℝ → ℝ → ℝ}
    (h : ∀ ⦃a T : ℝ⦄, 0 < a → a ≤ T → ∀ n, Strip a T n true false f) (n : ℕ) :
    LoopLocal (fun t z => iteratedDeriv n (arcReflect (f t)) z) := by
  have hf : ArcLocal (stripJet f n) := by
    intro a T ha hT
    exact ((h ha hT n).jet le_rfl).base.cont
  have hh (t : ℝ) (ht : 0 < t) := arcReflect_of_strip (h ht le_rfl)
    (show t ∈ Icc t t from ⟨le_rfl,le_rfl⟩)
  have hc (t : ℝ) (ht : 0 < t) : Continuous (arcMirror n (stripJet f n t)) := by
    rw [← (hh t ht).2 n]
    exact ((contDiff_infty.mp (hh t ht).1 (n+1)).differentiable_iteratedDeriv n
      (by exact_mod_cast Nat.lt_succ_self n)).continuous
  intro a T ha hT
  apply (hf.mirror_cont hc ha hT).congr
  intro p hp
  exact congrFun ((hh p.1 (ha.trans_le hp.1.1)).2 n) p.2

namespace UnitFlow

variable {W : LoopData} {Q : ℝ → ℝ → ℝ} {R ω : ℝ} {l : ℝ → ℝ}

theorem loopX_local (h : UnitFlow R ω l W Q) : LoopLocal (loopX l W) := by
  have hc : ArcLocal (arcX l W) := fun _ _ _ _ => h.arcX_cont.continuousOn
  exact hc.fold_cont (n := 1) (fun _ ht => (h.loopX_smooth ht).continuous)

theorem loopY_local (h : UnitFlow R ω l W Q) : LoopLocal (loopY l W) := by
  have hc : ArcLocal (arcY l W) := fun _ _ _ _ => h.arcY_cont.continuousOn
  exact hc.mirror_cont (n := 0) (fun _ ht => (h.loopY_smooth ht).continuous)

theorem loopK_joint (h : UnitFlow R ω l W Q) (n : ℕ) :
    LoopLocal (fun t z => iteratedDeriv n (loopK W t) z) :=
  loop_jet_joint (f := fun t => W t 0) (fun _ _ ha hT i => (h.strip_all ha hT i).1) n

theorem loopK_local (h : UnitFlow R ω l W Q) : LoopLocal (loopK W) := by
  simpa only [iteratedDeriv_zero] using h.loopK_joint 0

theorem loopF_joint (h : UnitFlow R ω l W Q) (n : ℕ) :
    LoopLocal (fun t z => iteratedDeriv n (loopF l W t) z) :=
  loop_jet_joint (f := arcF l W) (fun _ _ ha hT => h.arcF_strip ha hT) n

theorem loopF_local (h : UnitFlow R ω l W Q) : LoopLocal (loopF l W) := by
  simpa only [iteratedDeriv_zero] using h.loopF_joint 0

end UnitFlow
end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.loop_jet_joint
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.loopX_local
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.loopY_local
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.loopK_joint
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.loopK_local
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.loopF_joint
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.loopF_local
