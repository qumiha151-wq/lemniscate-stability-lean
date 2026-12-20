import SolitonClassification.Reflection.RegularNeighborhood

/-! # Uniform separation of two endpoint values from a single limiting derivative -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Shooting
open Family.Pointwise
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set (Z × ℝ)} {F : Z × ℝ → Data ℝ} {a : Z} {b : ℝ}

theorem tail {p : Index → Prop} (h : ∀ᶠ n in 𝓝 (⊤:Index), p n) :
    ∃ N : ℕ, ∀ n : Index, (N:Index)≤n → p n := by
  obtain ⟨N,u⟩ := eventually_atTop.1 (ENat.tendsto_natCast_nhds_top.eventually h)
  refine ⟨N,fun n k => ?_⟩
  induction n using ENat.recTopCoe with
  | top => exact h.self_of_nhds
  | coe n => exact u n (by exact_mod_cast k)

def slope (F : Z × ℝ → Data ℝ) (a : Z) (b : ℝ) : Data ℝ := fderiv ℝ F (a,b) (0,1)

theorem slope_apply (F : Z × ℝ → Data ℝ) (a : Z) (b x : ℝ) (n : Index) :
    fderiv ℝ F (a,b) (0,x) n=x*slope F a b n := by
  rw [show ((0,x) : Z × ℝ)=x • ((0,1) : Z × ℝ) by simp,map_smul];rfl

theorem separation (s : ContDiffAt ℝ ∞ F (a,b)) (h : slope F a b ⊤≠0) :
    ∃ (N : ℕ) (r c : ℝ), 0<r ∧ 0<c ∧
      ∀ᶠ z in 𝓝 a, ∀ n : Index, (N:Index)≤n → ∀ x∈Metric.ball b r,
        ∀ y∈Metric.ball b r, c*‖x-y‖≤‖F (z,x) n-F (z,y) n‖ := by
  let c := ‖slope F a b ⊤‖/4
  have i : 0<c := div_pos (norm_pos_iff.mpr h) (by norm_num)
  have l : 2*c<‖slope F a b ⊤‖ := by unfold c;linarith [norm_pos_iff.mpr h]
  obtain ⟨N,k⟩ := tail ((slope F a b).continuous.norm.continuousAt.eventually
    (lt_mem_nhds l))
  have d := s.hasStrictFDerivAt (by simp)
  obtain ⟨r,j,v⟩ := Metric.mem_nhds_iff.mp ((Asymptotics.isLittleO_iff.mp d.isLittleO) i)
  refine ⟨N,r,c,j,i,?_⟩
  filter_upwards [Metric.ball_mem_nhds a j] with z g n m x p y q
  have w := v (show ((z,x),(z,y))∈Metric.ball ((a,b),(a,b)) r by
    simp only [Metric.mem_ball,Prod.dist_eq] at g p q ⊢
    exact max_lt (max_lt g p) (max_lt g q))
  change ‖F (z,x)-F (z,y)-fderiv ℝ F (a,b) ((z,x)-(z,y))‖≤c*‖(z,x)-(z,y)‖ at w
  rw [show (z,x)-(z,y)=(0,x-y) by simp [Prod.mk_sub_mk],Prod.norm_def,norm_zero,
    max_eq_right (norm_nonneg _)] at w
  have bnd := ((F (z,x)-F (z,y)-fderiv ℝ F (a,b) (0,x-y)).norm_coe_le_norm n).trans w
  rw [ContinuousMap.sub_apply,ContinuousMap.sub_apply,slope_apply] at bnd
  have u := norm_sub_le (F (z,x) n-F (z,y) n)
    (F (z,x) n-F (z,y) n-(x-y)*slope F a b n)
  rw [sub_sub_cancel,norm_mul] at u
  have e : 2*c<‖slope F a b n‖ := k n m
  linarith [mul_le_mul_of_nonneg_left e.le (norm_nonneg (x-y))]

end Shooting

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Shooting.separation
