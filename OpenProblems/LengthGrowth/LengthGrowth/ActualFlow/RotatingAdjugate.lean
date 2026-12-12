import LengthGrowth.ActualFlow.RotatingCells
import LengthGrowth.ActualFlow.RotatingTable

noncomputable section
namespace LengthGrowth.RotatingFront.Matching.Chain
open Tail

/-- The two free coordinates in the prescribed starting plane. -/
def inject : V2 →L[ℝ] State :=
  ContinuousLinearMap.pi ![0, at2 0, 0, 0, at2 1]

theorem inject_mem (w : V2) : inject w ∈ adjustable := ⟨rfl, rfl, rfl⟩

def det (R : V2 →L[ℝ] V2) : ℝ :=
  R ![1,0] 0 * R ![0,1] 1 - R ![0,1] 0 * R ![1,0] 1

def adj (R : V2 →L[ℝ] V2) : V2 →L[ℝ] V2 :=
  pair (R ![0,1] 1 • at2 0 - R ![0,1] 0 • at2 1)
    (R ![1,0] 0 • at2 1 - R ![1,0] 1 • at2 0)

theorem adj_mul (R : V2 →L[ℝ] V2) (w : V2) :
    R (adj R w) = det R • w := by
  have split (v : V2) :
      R v = v 0 • R ![1,0] + v 1 • R ![0,1] := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply eq2 <;> simp
  rw [split (adj R w)]
  apply eq2 <;> simp [adj,det] <;> ring

variable {n : ℕ} (M : Fin n → State →L[ℝ] State) (B : State →L[ℝ] V2)

def response : V2 →L[ℝ] V2 := (Q M B 0).comp inject

/-- Exact initial correction, without a fitted numerical inverse. -/
def seed : V2 →L[ℝ] State :=
  inject.comp ((det (response M B))⁻¹ • adj (response M B))

theorem hit_of_det (h : det (response M B) ≠ 0) (w : V2) :
    B (Z M (seed M B) n w) = w := by
  change response M B ((det (response M B))⁻¹ • adj (response M B) w) = w
  rw [map_smul, adj_mul, inv_smul_smul₀ h]

def earlier : ℕ → ℝ
  | 0 => 0
  | i+1 => max (earlier i) ‖Z M (seed M B) (64*i)‖

section
variable (P : Fin 896 → State →L[ℝ] State)

/-- Direct input for the columns field of the nominal table. No identities
for an inverse matrix or a Green column are required as input. -/
def exactColumns
    (h : det (response P B) ≠ 0)
    (term : ∀ i ≤ 14, ‖Z P (seed P B) (64*i)‖ ≤ 1)
    (back : ∀ j ≤ 14, earlier P B j * ‖Q P B (64*j)‖ ≤ 2)
    (diag : ∀ i ≤ 14, ‖D P B (seed P B) (64*i) (64*i)‖ ≤ 4)
    (near : ∀ i < 14, ‖D P B (seed P B) (64*(i+1)) (64*i)‖ ≤
      if i = 0 then 141/100 else 6/5)
    (left : ∀ i ≤ 896, ‖transfer P i (64*(i/64))‖ ≤ 21)
    (right : ∀ j ≤ 896, ‖transfer P (64*((j+63)/64)) j‖ ≤ 28)
    (cells : ∀ b < 14, ∃ f g u, Cell P (64*b) (64*(b+1)) f g u ∧ u ≤ 8700) :
    Columns P adjustable B := by
  have c : Compact P B (seed P B) (earlier P B) := {
    hit := hit_of_det P B h
    term := term
    major := by intro i _; rw [earlier]; exact le_max_right _ _
    inc := by intro i _; rw [earlier]; exact le_max_left _ _
    back := back
    diag := diag
    near := near
    left := left
    right := right
    short := by
      intro b hb i hi j hj hji
      obtain ⟨_,_,_,cell,cap⟩ := cells b hb
      exact (cell.middle i hi j hj hji).trans cap
  }
  exact c.toColumns adjustable (fun _ => inject_mem _)

end
end LengthGrowth.RotatingFront.Matching.Chain
#print axioms LengthGrowth.RotatingFront.Matching.Chain.exactColumns
