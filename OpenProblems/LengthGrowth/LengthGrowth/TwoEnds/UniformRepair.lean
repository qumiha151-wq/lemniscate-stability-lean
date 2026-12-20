import LengthGrowth.TwoEnds.ExactRepair

/-! # An exponentially small correction in the first four derivatives uniformly in the integer turn -/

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

open Corrector

variable {D C B N : ℝ} {w v : ℝ → ℝ}

variable {A : ℝ} {T : ℝ × ℝ → ℝ → ℝ}

theorem repair_small (p : 0 < A) : ∀ᶠ R : ℝ in atTop,
    2*exp (-R/256)*(2*R) ≤ radius A ∧ 4*A*exp (-R/256) ≤ 1/100 := by
  have t : Tendsto (fun R : ℝ => R/256) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have i := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp t).const_mul 1024
  have j := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp t).const_mul (4*A)
  rw [mul_zero] at i j
  filter_upwards [i.eventually (gt_mem_nhds (radius_pos p)),
    j.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100))] with R h u
  simp only [Function.comp_apply,pow_one,pow_zero,one_mul,← neg_div] at h u
  exact ⟨by linarith,u.le⟩

theorem uniform_repair (ha : Matching.Front a) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ R : ℝ in atTop, ∀ M ∈ Icc (R/2) (2*R),
      ∀ L ∈ Icc (R/2) (2*R), ∀ n : ℤ, L-M=n*π →
        D*exp (-R/256)/L ≤ 1/100 ∧ ∃ u : ℝ → ℝ,
          FixedSize u L (D*exp (-R/256)/L) ∧ Matched n M L (joinedCut a M L+u) := by
  obtain ⟨A,h,q⟩ := uniform_pair ha
  refine ⟨4*A,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),repair_small h,closure_bound ha] with R hr s r
  intro M m L l n i
  have j : 1 ≤ L := by linarith [l.1]
  have p := zero_lt_one.trans_le j
  have b := r M m L l n i
  have d := b.trans ((le_div_iff₀ p).mpr
    ((mul_le_mul_of_nonneg_left l.2 (by positivity)).trans s.1))
  obtain ⟨T,t⟩ := q L j
  obtain ⟨u,⟨c,g,w⟩,e⟩ := solve_deficit (by linarith [m.1]) j h t d
  refine ⟨(div_le_self (by positivity) j).trans s.2,u,⟨c,g,?_⟩,e⟩
  intro x k' t'
  apply (w x k' t').trans
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (inv_pos.mpr p).le
  linarith only [mul_le_mul_of_nonneg_left b h.le]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.repair_small
#print axioms LengthGrowth.TwoEnds.uniform_repair
