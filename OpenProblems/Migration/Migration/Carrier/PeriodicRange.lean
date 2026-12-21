import Migration.Carrier.CloseFrame

/-! # Exact range and all solutions of the periodic equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {a b c d x y f g : ℝ → ℝ} {s t : ℝ}


theorem periodic_range (c : Continuous f) (q : Function.Periodic f (2*π)) :
    (∃ V : Jet, Function.Periodic V.v (2*π) ∧ V.J = f) ↔ Balanced f := by
  constructor
  · rintro ⟨V,h,rfl⟩
    exact V.balanced h
  intro z
  obtain ⟨V,w,e⟩ := lifted_solves c 0 0
  exact ⟨V,w.symm ▸ lifted_period c q z 0 0,funext e⟩

theorem Jet.mix_J (V W : Jet) (a b s : ℝ) :
    (V.mix W a b).J s = a * V.J s + b * W.J s := by
  simp only [Jet.J,Jet.mix]
  ring

theorem periodic_diff {V W : Jet} (h : Function.Periodic V.v (2*π))
    (j : Function.Periodic W.v (2*π)) (e : V.J = W.J) :
    ∃ U Z, ∀ s, V.v s = W.v s + translate U Z s := by
  have z : Null (V.mix W 1 (-1)).v := by
    refine ⟨_,rfl,fun s => ?_⟩
    rw [Jet.mix_J,e]; ring
  obtain ⟨U,Z,d⟩ := periodic_null.mp ⟨z,V.mix_period _ _ h j⟩
  refine ⟨U,Z,fun s => ?_⟩
  have t := congrFun d s
  simp only [Jet.mix] at t
  linarith

theorem periodic_solutions (c : Continuous f) (q : Function.Periodic f (2*π)) :
    (∃ V : Jet, V.v = g ∧ Function.Periodic V.v (2*π) ∧ V.J = f) ↔
      Balanced f ∧ ∃ U Z, g = lifted f U Z := by
  constructor
  · rintro ⟨V,rfl,h,rfl⟩
    have z := V.balanced h
    obtain ⟨W,r,m⟩ := lifted_solves c 0 0
    obtain ⟨U,Z,e⟩ := periodic_diff h (show Function.Periodic W.v (2*π) by
      rw [r]; exact lifted_period c q z _ _) (funext m).symm
    refine ⟨z,U,Z,?_⟩
    funext s
    rw [e,r]
    simp only [lifted,mode,Chart.v,translate]
    ring
  rintro ⟨z,U,Z,rfl⟩
  obtain ⟨V,v,e⟩ := lifted_solves c U Z
  exact ⟨V,v,by rw [v]; exact lifted_period c q z _ _,funext e⟩

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.periodic_range
#print axioms MigrationGeometry.Carrier.periodic_solutions
