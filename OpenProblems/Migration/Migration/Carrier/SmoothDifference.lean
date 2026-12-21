import Migration.Carrier.FrozenDifferential

/-! # A first order difference with a smooth quotient on an arbitrary regular set -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {e : E → ℝ} {K : Set E}
  {f g u v : E → F}

def Expands (e : E → ℝ) (K : Set E) (f g : E → F) :=
  ∃ r : E → F, ∀ p ∈ K,
    f p = g p + e p • r p ∧ ContDiffAt ℝ ∞ f p ∧ ContDiffAt ℝ ∞ g p ∧ ContDiffAt ℝ ∞ r p

theorem Expands.step (h : ∀ p ∈ K, ContDiffAt ℝ ∞ e p)
    (d : ∀ p ∈ K, ContDiffAt ℝ ∞ f p) (b : ∀ p ∈ K, ContDiffAt ℝ ∞ g p) :
    Expands e K (fun p => f p + e p • g p) f :=
  ⟨g,fun p hp => ⟨rfl,(d p hp).add ((h p hp).smul (b p hp)),d p hp,b p hp⟩⟩

theorem Expands.fixed (e : E → ℝ) (d : ∀ p ∈ K, ContDiffAt ℝ ∞ f p) :
    Expands e K f f := by
  refine ⟨fun _ => 0,fun p hp => ⟨?_,d p hp,d p hp,contDiffAt_const⟩⟩
  simp

theorem Expands.const (e : E → ℝ) (K : Set E) (c : F) :
    Expands e K (fun _ => c) (fun _ => c) :=
  Expands.fixed e fun _ _ => contDiffAt_const

theorem Expands.add (a : Expands e K f g) (b : Expands e K u v) :
    Expands e K (fun p => f p + u p) (fun p => g p + v p) := by
  obtain ⟨r,h⟩ := a
  obtain ⟨s,j⟩ := b
  refine ⟨fun p => r p + s p,?_⟩
  intro p hp
  obtain ⟨l,d,m,n⟩ := h p hp
  obtain ⟨k,t,w,y⟩ := j p hp
  exact ⟨by dsimp only; rw [l,k,smul_add]; abel,d.add t,m.add w,n.add y⟩

theorem Expands.sub (a : Expands e K f g) (b : Expands e K u v) :
    Expands e K (fun p => f p - u p) (fun p => g p - v p) := by
  obtain ⟨r,h⟩ := a
  obtain ⟨s,j⟩ := b
  refine ⟨fun p => r p - s p,?_⟩
  intro p hp
  obtain ⟨l,d,m,n⟩ := h p hp
  obtain ⟨k,t,w,y⟩ := j p hp
  exact ⟨by dsimp only; rw [l,k,smul_sub]; abel,d.sub t,m.sub w,n.sub y⟩

theorem Expands.map (a : Expands e K f g)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) :
    Expands e K (fun p => L (f p)) (fun p => L (g p)) := by
  obtain ⟨r,h⟩ := a
  refine ⟨fun p => L (r p),?_⟩
  intro p hp
  obtain ⟨l,d,m,n⟩ := h p hp
  exact ⟨by dsimp only; rw [l,map_add,map_smul],L.contDiff.contDiffAt.comp p d,
    L.contDiff.contDiffAt.comp p m,L.contDiff.contDiffAt.comp p n⟩

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Expands.step
#print axioms MigrationGeometry.Carrier.Modulation.Expands.fixed
#print axioms MigrationGeometry.Carrier.Modulation.Expands.add
#print axioms MigrationGeometry.Carrier.Modulation.Expands.sub
#print axioms MigrationGeometry.Carrier.Modulation.Expands.map
