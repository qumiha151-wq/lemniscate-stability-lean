import SolitonClassification.Ray.MulticolorCell

/-! # Sampling a continuous field on a cube, allowing non-strict boundary signs -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Cube
variable {ι : Type}

abbrev Space (ι : Type) := ι → ℝ

def unit (ι : Type) := Icc (0:Space ι) 1
def point (N : ℕ) (x : Grid ι) : Space ι := fun j => (x j:ℝ)/N

def Signs (F : Space ι → Space ι) :=
  ∀ x∈unit ι, ∀ i, (x i=0 → F x i≤0) ∧ (x i=1 → 0≤F x i)

def paint (N : ℕ) (F : Space ι → Space ι) : Label ι :=
  fun i x => if x i=0 then 0 else if x i=N then 1 else if F (point N x) i≤0 then 0 else 1

variable {N : ℕ} {x : Grid ι} {F : Space ι → Space ι}

theorem paint_faces (h : 0<N) (F : Space ι → Space ι) : Faces N (paint N F) := by
  intro i z
  exact ⟨fun v => by simp [paint,v],fun v => by simp [paint,v,h.ne']⟩

theorem point_mem (h : 0<N) (u : ∀ j, x j≤N) : point N x∈unit ι := by
  have v : 0<(N:ℝ) := by exact_mod_cast h
  constructor
  · intro i
    change 0≤(x i:ℝ)/N
    positivity
  · intro i
    exact (div_le_one v).mpr (by exact_mod_cast u i)

theorem color (h : 0<N) (p : Signs F) (v : point N x∈unit ι) (i : ι) :
    (paint N F i x=0 ∧ F (point N x) i≤0) ∨ (paint N F i x=1 ∧ 0≤F (point N x) i) := by
  by_cases a : x i=0
  · exact Or.inl ⟨(paint_faces h F i x).1 a,(p _ v i).1 (by simp [point,a])⟩
  by_cases b : x i=N
  · have e : (N:ℝ)≠0 := by exact_mod_cast h.ne'
    exact Or.inr ⟨(paint_faces h F i x).2 b,(p _ v i).2 (by simp [point,b,e])⟩
  unfold paint
  rw [if_neg a,if_neg b]
  split
  · exact Or.inl ⟨rfl,by assumption⟩
  · exact Or.inr ⟨rfl,by linarith⟩

end Cube

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Cube.color
#print axioms ClosedSimilarity.Limits.Ray.Cube.paint_faces
