import SolitonClassification.Limits.ScaledLimit

/-! # Two physical phase trajectories with a bounded normalized difference -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

def gap (c : ℕ → ℝ) (f g : ℕ → ℝ → State) (n : ℕ) (x : ℝ) :=
  c n • (f n x-g n x)

def amplified (L : Input → State) (r c : ℕ → ℝ) (f g : ℕ → ℝ → State) (n : ℕ) (x : ℝ) :=
  c n • (L (packed (r n) x (f n x))-L (packed (r n) x (g n x)))

structure Pair (r c : ℕ → ℝ) (f g : ℕ → ℝ → State) (z : State) : Prop where
  limit : Tendsto r atTop atTop
  pos : 0<W z
  first : ∀ n, Trajectory (r n) (f n)
  second : ∀ n, Trajectory (r n) (g n)
  left : Near f z
  right : Near g z
  bound : ∀ n x, ‖gap c f g n x‖≤1

theorem speed_live {z : State} (h : 0<W z) (t : ℝ) :
    inputSpeed (data 0 t,z)≠0 := by
  simp only [inputSpeed,data,speed,zero_mul,zero_div,sub_zero]
  exact (Real.sqrt_pos.mpr h).ne'

namespace Pair
variable {r c : ℕ → ℝ} {f g : ℕ → ℝ → State} {z : State}
    (a : Pair r c f g z)
include a

theorem subsequence {φ : ℕ → ℕ} (i : StrictMono φ) :
    Pair (r ∘ φ) (c ∘ φ) (f ∘ φ) (g ∘ φ) z :=
  ⟨a.limit.comp i.tendsto_atTop,a.pos,fun _ => a.first _,fun _ => a.second _,
    a.left.comp i,a.right.comp i,fun _ => a.bound _⟩

theorem bounded {L : Input → State} (s : ∀ t, ContDiffAt ℝ 1 L (data 0 t,z)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n in atTop, ∀ x, ‖amplified L r c f g n x‖≤C := by
  obtain ⟨C,i,m⟩ := data_bounds a.limit a.left a.right s
  refine ⟨C,i,?_⟩
  filter_upwards [m] with n b
  intro x
  rw [amplified,norm_smul]
  apply (mul_le_mul_of_nonneg_left (b x).2 (norm_nonneg _)).trans
  rw [mul_left_comm,←norm_smul]
  exact mul_le_of_le_one_right i.le (a.bound n x)

end Pair

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.Pair.bounded
