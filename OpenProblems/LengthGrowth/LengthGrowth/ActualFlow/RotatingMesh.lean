import LengthGrowth.ActualFlow.RotatingTerminal
import LengthGrowth.ActualFlow.RotatingExactStep
import LengthGrowth.ActualFlow.RotatingGlue

noncomputable section
open Set Filter Topology

namespace LengthGrowth.RotatingFront.Matching
variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {n : ℕ} {F : E → E}

/-- A finite collection of approximate steps together with its checked
linear boundary inverse. The steps agree at their nominal endpoints. -/
structure Mesh (F : E → E) (n : ℕ) (d : Terminal E H G) (L : Submodule ℝ E) where
  count : n ≤ 896
  p : Fin (n+1) → E
  step : Fin n → Step F
  first : ∀ i, (step i).q 0 = p i.castSucc
  last : ∀ i, (step i).q 1 = p i.succ
  columns : Columns (fun i => (step i).V 1) L (d.P.comp d.T)

namespace Mesh
variable {L : Submodule ℝ E} {d : Terminal E H G} (m : Mesh F n d L)
variable [CompleteSpace E]

theorem hit (g : Graph H) (hf : Continuous F) :
    ∃ u : Fin (n+1) → E, ‖u‖ ≤ radius ∧ u 0 ∈ L ∧
      d.B (d.offset (u (Fin.last n)) - g.c (d.offset (u (Fin.last n))) (d.Z (u (Fin.last n)))) = 0 ∧
      ∀ i : Fin n, ∃ y : ℝ → E,
        y 0 = m.p i.castSucc + u i.castSucc ∧ y 1 = m.p i.succ + u i.succ ∧
        ∀ t ∈ I, HasDerivAt y (F (y t)) t ∧ ‖y t-(m.step i).q t‖ ≤ 3/10^12 := by
  choose r hr hdiff hsol using fun i => (m.step i).exact_step hf
  obtain ⟨u,hu,init,trans,bd⟩ := m.columns.match_nodes m.count r (d.correction g)
    hr hdiff (d.size g) (d.lip g)
  refine ⟨u,hu,init,d.exact_offset g _ bd,?_⟩
  intro i
  obtain ⟨y,sy,ey,dy⟩ := hsol i _ ((norm_le_pi_norm u i.castSucc).trans hu)
  rw [m.first] at sy
  rw [m.last,add_assoc,←trans i] at ey
  exact ⟨y,sy,ey,dy⟩

/-- The terminal condition uses only S restricted to the nullspace of
B, together with the vanishing stable projection of the tail correction. -/
theorem half_line (g : Graph H) (hf : Continuous F)
    (S : H →L[ℝ] H) (ker : ∀ v, d.B v = 0 → S v = v)
    (flat : ∀ x z, ‖x‖ ≤ 3*radius → |z| ≤ radius → S (g.c x z) = 0)
    (goal : E → ℝ → E → Prop)
    (tail : ∀ v, ‖v‖ ≤ radius → d.offset v = S (d.offset v) + g.c (d.offset v) (d.Z v) →
      ∃ y : ℝ → E, y 0 = m.p (Fin.last n) + v ∧
        ∀ t, 0 ≤ t → HasDerivAt y (F (y t)) t ∧ goal v t (y t)) :
    ∃ u : Fin (n+1) → E, ‖u‖ ≤ radius ∧ u 0 ∈ L ∧
      ∃ y : ℝ → E, y 0 = m.p 0 + u 0 ∧ (∀ t, 0 ≤ t → HasDerivAt y (F (y t)) t) ∧
        (∀ i : Fin n, ∀ t ∈ I, ‖y ((i.val:ℝ)+t) - (m.step i).q t‖ ≤ 3/10^12) ∧
        ∀ t, 0 ≤ t → goal (u (Fin.last n)) t (y ((n:ℝ)+t)) := by
  obtain ⟨u,hu,init,cnd,hsol⟩ := m.hit g hf
  have nv := (norm_le_pi_norm u (Fin.last n)).trans hu
  obtain ⟨bx,bz⟩ := d.data nv
  have e := ker _ cnd
  rw [map_sub,flat _ _ bx bz,sub_zero] at e
  obtain ⟨y,sy,dy⟩ := tail _ nv (sub_eq_iff_eq_add.mp e.symm)
  choose f sf ef df using hsol
  obtain ⟨z,sz,dz,front,rear⟩ := join_chain (F := F) (fun j => m.p j+u j) f
    (fun i => ⟨sf i,ef i,fun t ht => (df i t ht).1⟩) y sy (fun t ht => (dy t ht).1)
  refine ⟨u,hu,init,z,sz,dz,?_,?_⟩
  · intro i t ht
    rw [front i t ht]
    exact (df i t ht).2
  · intro t ht
    rw [rear t ht]
    exact (dy t ht).2

end Mesh
end LengthGrowth.RotatingFront.Matching
#print axioms LengthGrowth.RotatingFront.Matching.Mesh.half_line
