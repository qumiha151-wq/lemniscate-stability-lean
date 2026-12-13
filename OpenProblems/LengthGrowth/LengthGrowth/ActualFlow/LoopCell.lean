import LengthGrowth.ActualFlow.ArcFold
import LengthGrowth.ActualFlow.ArcMirrorStrip
import LengthGrowth.ActualFlow.ArcClose

/-! The four reflected pieces are obtained by two independent signs.
The same coordinate and signs work for the whole time evolution. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a T : ℝ} {n : ℕ} {i j k m : Bool} {f g : ℝ → ℝ → ℝ}

variable {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {R ω₀ : ℝ} {l : ℝ → ℝ}

variable {t z : ℝ}
open scoped ContDiff

structure LoopCell (z x s d : ℝ) : Prop where
  mem : x ∈ Icc (0:ℝ) 1
  sign : s = 1 ∨ s = -1
  direction : d = 1 ∨ d = -1
  fold : ∀ (n : ℕ) (f : ℝ → ℝ), arcFold n f z = d^n * f x
  mirror : ∀ (n : ℕ) (f : ℝ → ℝ), arcMirror n f z = s * (d^n * f x)

private theorem arc_sign (k : ℤ) : (-1:ℝ)^k = 1 ∨ (-1:ℝ)^k = -1 := by
  cases k with
  | ofNat n => simpa using (neg_one_pow_eq_or (R := ℝ) n)
  | negSucc n =>
    rw [Int.negSucc_eq, zpow_neg,← inv_zpow,inv_neg,inv_one]
    simpa only [← zpow_natCast, Nat.cast_add, Nat.cast_one] using (neg_one_pow_eq_or (R := ℝ) (n+1))

theorem loop_cell (z : ℝ) : ∃ x s d, LoopCell z x s d := by
  let k := ⌊z/2⌋
  let y := z - 2*(k:ℝ)
  have hl : 0 ≤ y := by unfold y k; linarith [Int.floor_le (z/2)]
  have hu : y < 2 := by unfold y k; linarith [Int.lt_floor_add_one (z/2)]
  by_cases he : y ≤ 1
  · refine ⟨y,(-1:ℝ)^k,1,⟨hl,he⟩,arc_sign k,.inl rfl,?_,?_⟩ <;>
      intro n f <;> simp only [arcMirror,arcFold,one_pow,one_mul,y,k] <;> rw [if_pos he]
  · refine ⟨2-y,(-1:ℝ)^k,-1,⟨by linarith,by linarith⟩,arc_sign k,.inr rfl,?_,?_⟩ <;>
      intro n f <;> simp only [arcMirror,arcFold,y,k] <;> rw [if_neg he]

abbrev LoopData := ℝ → Fin 5 → ℝ → ℝ
def loopX (l : ℝ → ℝ) (W : LoopData) (t : ℝ) := arcFold 1 (arcX l W t)
def loopY (l : ℝ → ℝ) (W : LoopData) (t : ℝ) := arcMirror 0 (arcY l W t)
def loopTheta (l : ℝ → ℝ) (W : LoopData) (t : ℝ) := arcMirror 1 (arcTheta l W t)
def loopK (W : LoopData) (t : ℝ) := arcReflect (W t 0)
def loopA (l : ℝ → ℝ) (W : LoopData) (t : ℝ) := arcFold 1 (arcA l W t)
def loopF (l : ℝ → ℝ) (W : LoopData) (t : ℝ) := arcReflect (arcF l W t)

theorem LoopCell.cos {x s d : ℝ} (hc : LoopCell z x s d) (l : ℝ → ℝ) (W : LoopData) (t : ℝ) :
    Real.cos (loopTheta l W t z) = Real.cos (arcTheta l W t x) := by
  rw [loopTheta,hc.mirror]
  rcases hc.sign with rfl|rfl <;> rcases hc.direction with rfl|rfl <;> simp

theorem LoopCell.sin {x s d : ℝ} (hc : LoopCell z x s d) (l : ℝ → ℝ) (W : LoopData) (t : ℝ) :
    Real.sin (loopTheta l W t z) = s * (d * Real.sin (arcTheta l W t x)) := by
  rw [loopTheta,hc.mirror]
  rcases hc.sign with rfl|rfl <;> rcases hc.direction with rfl|rfl <;> simp


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.loop_cell
