import SolitonClassification.ArcImmersions

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Images
open scoped ComplexConjugate

def mirror (j : Bool) (z : ℂ) := if j then conj z else z

def sim (j : Bool) (a b : ℂ) (z : ℂ) := a*mirror j z+b

def Related (S T : Set ℂ) :=
  ∃ (j : Bool) (a b : ℂ), a≠0 ∧ T=sim j a b '' S

variable {S T U : Set ℂ}

theorem mirror_nonzero (j : Bool) {a : ℂ} (v : a≠0) : mirror j a≠0 := by
  cases j <;> simp [mirror,v]

theorem inverse_sim (j : Bool) {a : ℂ} (b z : ℂ) (v : a≠0) :
    sim j (mirror j a)⁻¹ (-(mirror j a)⁻¹*mirror j b) (sim j a b z)=z := by
  have d : conj a≠0 := by simpa using v
  cases j <;> simp [mirror,sim] <;> field_simp <;> ring

theorem compose_sim (j k : Bool) (a b c d z : ℂ) :
    sim k c d (sim j a b z) =
      sim (j ^^ k) (c*mirror k a) (c*mirror k b+d) z := by
  cases j <;> cases k <;> simp [sim,mirror] <;> ring

theorem Related.refl (S : Set ℂ) : Related S S := by
  refine ⟨false,1,0,one_ne_zero,?_⟩
  have a : sim false 1 0=id := funext fun x => by simp [sim,mirror]
  rw [a,Set.image_id]

theorem Related.symm (h : Related S T) : Related T S := by
  obtain ⟨j,a,b,v,rfl⟩ := h
  refine ⟨j,(mirror j a)⁻¹,-(mirror j a)⁻¹*mirror j b,
    inv_ne_zero (mirror_nonzero j v),?_⟩
  ext z
  constructor
  · intro hz
    exact ⟨_,⟨z,hz,rfl⟩,inverse_sim j b z v⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rwa [inverse_sim j b x v]

theorem Related.trans (e : Related S T) (f : Related T U) : Related S U := by
  obtain ⟨j,a,b,v,rfl⟩ := e
  obtain ⟨k,c,d,w,rfl⟩ := f
  refine ⟨j ^^ k,c*mirror k a,c*mirror k b+d,mul_ne_zero w (mirror_nonzero k v),?_⟩
  rw [Set.image_image]
  simp only [compose_sim]

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Related.refl
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Related.symm
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Related.trans
