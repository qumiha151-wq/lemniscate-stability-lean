import Migration.Carrier.MassProjection

/-! # Canonical periodic inverse on the complement of the translations -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {a b c d x y f g : ℝ → ℝ} {s t : ℝ}


def inverse (f : ℝ → ℝ) := remove (lifted f 0 0)

theorem unique_balanced {V W : Jet} (h : Function.Periodic V.v (2*π))
    (j : Function.Periodic W.v (2*π)) (e : V.J = W.J)
    (b : Balanced V.v) (d : Balanced W.v) : V.v = W.v := by
  obtain ⟨U,Z,r⟩ := periodic_diff h j e
  have t := translate_cont U Z
  have a : Balanced (translate U Z) := by
    obtain ⟨m,n⟩ := b
    rw [funext r,moment_add ty_cont W.cv t,d.1,zero_add] at m
    rw [funext r,moment_add tx_cont W.cv t,d.2,zero_add] at n
    exact ⟨m,n⟩
  obtain ⟨rfl,rfl⟩ := balanced_translate a
  funext s
  rw [r]; simp [translate]

theorem inverse_solves (c : Continuous f) (q : Function.Periodic f (2*π)) (z : Balanced f) :
    ∃ V : Jet, V.v = inverse f ∧ Function.Periodic V.v (2*π) ∧ Balanced V.v ∧ V.J = f := by
  obtain ⟨W,w,_⟩ := lifted_solves c 0 0
  have m : Continuous (lifted f 0 0) := w ▸ W.cv
  have e : ∃ U Z, inverse f = lifted f U Z := by
    refine ⟨moment ty (lifted f 0 0) / (4*π/3),-moment tx (lifted f 0 0) / (2*π/3),?_⟩
    funext s
    unfold inverse remove
    generalize moment ty (lifted f 0 0) / (4*π/3) = U
    generalize -moment tx (lifted f 0 0) / (2*π/3) = V
    simp only [lifted,mode,Chart.v,translate]
    ring
  obtain ⟨V,v,h,u⟩ := (periodic_solutions c q).mpr ⟨z,e⟩
  exact ⟨V,v,h,by rw [v]; exact remove_balanced m,u⟩

theorem cell_inverse (c : Continuous f) (q : Function.Periodic f (2*π)) :
    Balanced f ↔ ∃! u, ∃ V : Jet, V.v = u ∧ Function.Periodic V.v (2*π) ∧
      Balanced V.v ∧ V.J = f := by
  constructor
  · intro z
    obtain ⟨W,w,h,b,rfl⟩ := inverse_solves c q z
    refine ⟨inverse W.J,⟨W,w,h,b,rfl⟩,?_⟩
    rintro u ⟨V,rfl,j,d,e⟩
    exact (unique_balanced j h e d b).trans w
  rintro ⟨_,⟨V,_,p,_,rfl⟩,_⟩
  exact V.balanced p

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.unique_balanced
#print axioms MigrationGeometry.Carrier.inverse_solves
#print axioms MigrationGeometry.Carrier.cell_inverse
