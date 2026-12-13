import LengthGrowth.ActualFlow.TimeLadderBase
import LengthGrowth.ActualFlow.TimeAlgebra

/-! Closure of mixed regularity under pointwise algebra. Spatial
differentiation never reduces the available order in time. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join.Ladder
set_option maxHeartbeats 120000

variable {n k : ℕ} {f g : ℝ → ℝ → ℝ}

theorem add (h : Ladder n k f) (h' : Ladder n k g) :
    Ladder n k (fun t z => f t z + g t z) := by
  induction k generalizing f g with
  | zero => exact h.base.add h'.base
  | succ k ih =>
    obtain ⟨u,du,hu⟩ := h.step
    obtain ⟨v,dv,hv⟩ := h'.step
    refine Ladder.of_step (g := fun t z => u t z + v t z) (h.base.add h'.base) ?_ (ih hu hv)
    intro t ht z hz
    exact (du t ht z hz).add (dv t ht z hz)

theorem sub (h : Ladder n k f) (h' : Ladder n k g) :
    Ladder n k (fun t z => f t z - g t z) := by
  induction k generalizing f g with
  | zero => exact h.base.sub h'.base
  | succ k ih =>
    obtain ⟨u,du,hu⟩ := h.step
    obtain ⟨v,dv,hv⟩ := h'.step
    refine Ladder.of_step (g := fun t z => u t z - v t z) (h.base.sub h'.base) ?_ (ih hu hv)
    intro t ht z hz
    exact (du t ht z hz).sub (dv t ht z hz)

theorem neg (h : Ladder n k f) : Ladder n k (fun t z => -f t z) := by
  induction k generalizing f with
  | zero => exact h.base.neg
  | succ k ih =>
    obtain ⟨u,du,hu⟩ := h.step
    refine Ladder.of_step (g := fun t z => -u t z) h.base.neg ?_ (ih hu)
    intro t ht z hz
    exact (du t ht z hz).neg

theorem mul (h : Ladder n k f) (h' : Ladder n k g) :
    Ladder n k (fun t z => f t z * g t z) := by
  induction k generalizing f g with
  | zero => exact h.base.mul h'.base
  | succ k ih =>
    obtain ⟨u,du,hu⟩ := h.step
    obtain ⟨v,dv,hv⟩ := h'.step
    refine Ladder.of_step (g := fun t z => u t z * g t z + f t z * v t z)
      (h.base.mul h'.base) ?_ (Ladder.add (ih hu h'.down) (ih h.down hv))
    intro t ht z hz
    exact (du t ht z hz).mul (dv t ht z hz)

#print axioms add
#print axioms sub
#print axioms neg
#print axioms mul

end LengthGrowth.RotatingFront.Rows.Join.Ladder
