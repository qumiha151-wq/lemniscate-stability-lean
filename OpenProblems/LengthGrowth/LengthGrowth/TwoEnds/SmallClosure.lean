import LengthGrowth.TwoEnds.CommonInterval
import LengthGrowth.ActualFlow.SeedPosition

/-! # Uniform exponential smallness for every turning number whose ends lie in the window -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows LengthGrowth.RotatingFront.Rows.Join

open Real

variable {a : Profile} {M L R : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

open LengthGrowth.Inflections

theorem seed_projection (ha : Matching.Front a) :
    ∀ᶠ R : ℝ in atTop, ∀ L : ℝ, R/2 ≤ L →
      |position L (truncated a L)| ≤ exp (-R/256) := by
  have v : Tendsto (fun R : ℝ => R/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  obtain ⟨T,d⟩ := eventually_atTop.mp (seed_position ha)
  filter_upwards [v.eventually (eventually_ge_atTop T)] with R h
  intro L i
  exact (d L (h.trans i)).trans (exp_le_exp.mpr (by linarith))

theorem closure_bound (ha : Matching.Front a) :
    ∀ᶠ R : ℝ in atTop, ∀ M ∈ Icc (R/2) (2*R), ∀ L ∈ Icc (R/2) (2*R),
      ∀ n : ℤ, L-M=n*π → ‖deficit n M L (joinedCut a M L)‖ ≤ 2*exp (-R/256) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),common_interval ha,seed_projection ha] with R p h z
  intro M m L l n v
  rw [seed_readings ha (by linarith [m.1]) (by linarith [l.1]),norm_prod_le_iff]
  simp only [Real.norm_eq_abs]
  constructor
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp (h M m), abs_le.mp (h L l), v]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_neg]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (z M m.1))
    (z L l.1)).trans_eq (by ring)

def minusEnd (n : ℤ) (R : ℝ) := R-n*π/2
def plusEnd (n : ℤ) (R : ℝ) := R+n*π/2

theorem end_window (n : ℤ) :
    ∀ᶠ R : ℝ in atTop, minusEnd n R ∈ Icc (R/2) (2*R) ∧
      plusEnd n R ∈ Icc (R/2) (2*R) ∧ plusEnd n R - minusEnd n R = n*π := by
  filter_upwards [eventually_ge_atTop |n*π|] with R h
  unfold minusEnd plusEnd
  have i := abs_le.mp h
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by ring⟩

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.seed_projection
#print axioms LengthGrowth.TwoEnds.closure_bound
#print axioms LengthGrowth.TwoEnds.end_window
