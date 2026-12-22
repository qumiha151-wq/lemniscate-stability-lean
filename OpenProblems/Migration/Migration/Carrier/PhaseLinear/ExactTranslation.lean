import Migration.Carrier.PhaseLinear.NormalReduction

/-! # Every slow two-component input realizes its full translation profile -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace PhaseLinear

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

variable {A B σ : ℝ}

theorem Tangent.undo (D : Tangent) (t a : ℝ) (v : Vec) :
    act D.divide.mat t a (act D.multiply.mat t a v) = v :=
  D.divide.inverse D.multiply t a (fun z => mul_div_cancel_left₀ z (D.nonzero (t,a))) v

theorem translation_value (D : Tangent) (t a x : ℝ) (f w u h j : Vec)
    (e : residual D.system t a w u h j = act D.multiply.mat t a f) :
    normalSymbol D t a x w u h j = along x f := by
  rw [normalSymbol,e,D.undo]

theorem translation_solution (D : Tangent) (l : A ≤ B) (G : Solver D.system A B)
    (f : ContinuousData A B) (t : ℝ) (ht : t ∈ Icc A B) (a x : ℝ)
    (v : Vec) (r : vector l 0 0 f t a = act D.multiply.mat t a v) :
    normalSymbol D t a x (vector l 0 0 (f + G.Ac (G.sup f)) t a)
      (vector l 2 0 (G.sup f) t a) (vector l 2 1 (G.sup f) t a)
        (vector l 2 2 (G.sup f) t a) = along x v := by
  apply translation_value
  rw [residual,vector_add,G.continuous_op.physical l _ ht a,add_sub_cancel_right,r]

theorem trajectory_clocks (l : A < B) (s : 0 < ε)
    (h : Modulation.RegularOn Y (Icc (A-ε) (B+ε))) (v : Modulation.Cyclic Y) :
    ∃ (D : Tangent) (G : Solver D.system A B) (K d : ℝ),
      D.Fits Y A B ∧ Rate D.c A B d ∧ 0 ≤ K ∧
      ∀ e : ℝ, e ≠ 0 → ∃ g : Dilation A B (A/speed e) (B/speed e) (speed e), g.Joint G K := by
  obtain ⟨D,G,K,r,j,k,_⟩ := phase_inverse l s h v
  obtain ⟨d,t⟩ := D.rate A B
  exact ⟨D,G,K,d,r,t,j,fun _ n => ⟨dilation l.le n,Dilation.joint _ G k⟩⟩

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.Tangent.undo
#print axioms MigrationGeometry.Carrier.PhaseLinear.translation_value
#print axioms MigrationGeometry.Carrier.PhaseLinear.translation_solution
#print axioms MigrationGeometry.Carrier.PhaseLinear.trajectory_clocks
