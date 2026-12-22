import Migration.Carrier.Macro.TimeRepresentation

/-! # Derive the terminal equation and both traces from free-end tests -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Evolution
variable {a b : ℝ} {I : Type*} {A : I → I → Paths a b} {W : I → Form a b}

variable {l : a ≤ b} {S : I → Form a b} {w : I → Paths a b}

variable {v : I → Paths a b}
def Transposed (A : I → I → Paths a b) (w v : I → Paths a b) :=
  ∀ j, HasSum (fun i => A i j * w i) (v j)

theorem Represents.pair (p : Represents l W w) (s : Transposed A w v)
    (j : I) (f : Paths a b) : HasSum (fun i => W i (f*A i j)) (test l f (v j)) := by
  apply ((test l f).hasSum (s j)).congr_fun
  intro i
  rw [p i,test_mul]

theorem Erases.end_eq (h : a < b) (e : Erases h.le A W)
    (p : Represents h.le W w) (s : Transposed A w v) (j : I) :
    w j = endTest h.le (v j) := by
  apply test_ext _ _ h
  intro f
  rw [← p,← transpose]
  exact (e.integral j f).unique (p.pair s j _)

theorem Erases.trace (h : a < b) (e : Erases h.le A W)
    (p : Represents h.le W w) (s : Transposed A w v) (j : I) :
    w j ⟨a,left_mem_Icc.mpr h.le⟩ = 0 ∧ w j ⟨b,right_mem_Icc.mpr h.le⟩ = 0 ∧
    Evolves (w j) (incl a b (-(v j))) := by
  rw [e.end_eq h p s j]
  refine ⟨endTest_left _ _ ?_,sub_self _,endTest_evolves h.le (v j)⟩
  have r := p.pair s j 1
  simp only [one_mul] at r
  exact r.unique (e.const j)

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Erases.end_eq
#print axioms MigrationGeometry.Carrier.Macro.Erases.trace
