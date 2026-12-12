import SolitonClassification.ExactTurnModel

noncomputable section
open Set Real Filter
open scoped Topology
namespace ClosedSimilarity.ExactTurn

variable {a L p t : ℝ} (z : PeriodicSupportProfile a 0 L) (x : ℝ → ℝ)

def comparison (p s : ℝ) : ℝ := M a p (z.k s) (z.v s) (z.force s) (z.q s) (x s)

theorem comparison_continuous (hx : Continuous x) (p : ℝ) :
    Continuous (comparison z x p) := by
  have ck := z.continuous_k
  have cv := z.continuous_v
  have cq := z.continuous_q
  have cf : Continuous z.force := (continuous_const.mul z.continuous_p).sub (continuous_const.mul z.continuous_q)
  unfold comparison M V U FB QB vB K
  fun_prop

theorem comparison_zero {u : ℝ} (ku : z.k u = 0) (fu : z.force u = 0)
    (xu : sin (x u) = 0) (p : ℝ) : comparison z x p u = 0 := by
  simp [comparison,M,V,U,FB,K,xu,ku,fu]

private theorem der_U (hp : 0 < p) (hu : x t ∈ Ioo (0:ℝ) π)
    (dx : HasDerivAt x (2 * z.k t / 3) t) :
    HasDerivAt (fun s => U (z.k s) p (x s)) (z.k t * (z.v t - vB p (x t))) t := by
  apply ((((z.dk t).pow 2).sub ((model_slope hp hu dx).pow 2)).div_const 2).congr_deriv
  have pos := K_pos hp hu
  field_simp
  ring

private theorem der_V (ha : 0 < a) (hp : 0 < p) (hu : x t ∈ Ioo (0:ℝ) π)
    (dx : HasDerivAt x (2 * z.k t / 3) t) :
    HasDerivAt (fun s => V (z.force s) p (x s)) (a * z.k t * (z.q t - QB a p (x t))) t := by
  apply ((((z.dp t).const_mul (-a)).sub ((z.dq t).const_mul 0)).sub
    (model_force ha hp hu dx)).congr_deriv
  ring

set_option maxHeartbeats 900000 in
theorem comparison_slope (ha : 0 < a) (hp : 0 < p) (rate : p^2 = 6*a/5)
    (hu : x t ∈ Ioo (0:ℝ) π) (kn : 0 ≤ z.k t)
    (dx : HasDerivAt x (2 * z.k t / 3) t) :
    ∃ d, HasDerivAt (comparison z x p) d t ∧ 0 ≤ d ∧
      (d = 0 → z.k t = K p (x t) ∧ z.force t = FB p (x t)) := by
  have ck : HasDerivAt (fun s => z.v s - vB p (x s))
      (z.force t - z.k t ^ 3 / 2 + 2 / 9 * z.k t * K p (x t)^2) t := by
    apply ((z.dv t).sub (model_acceleration hp hu dx)).congr_deriv
    dsimp only [PeriodicSupportProfile.force]
    ring
  have cq : HasDerivAt (fun s => z.q s - QB a p (x s))
      (1 - z.k t / K p (x t) - z.k t * V (z.force t) p (x t) / a) t := by
    apply ((z.dq t).sub (model_support ha hp rate hu dx)).congr_deriv
    dsimp only [V,PeriodicSupportProfile.force]
    field_simp
    ring
  refine ⟨_, (((der_V z x ha hp hu dx).mul ck).sub
    (((der_U z x hp hu dx).const_mul a).mul cq)), ?_⟩
  apply positive_form ha hp rate hu kn
  have pos := K_pos hp hu
  simp only [V,U,FB]
  field_simp
  ring

theorem equal_turn_rigidity {l r : ℝ} (ha : 0 < a) (hp : 0 < p) (rate : p^2 = 6*a/5)
    (lr : l < r) (dx : ∀ s, HasDerivAt x (2 * z.k s / 3) s)
    (xl : x l = 0) (xr : x r = π) (xi : ∀ s ∈ Ioo l r, x s ∈ Ioo (0:ℝ) π)
    (kl : z.k l = 0) (kr : z.k r = 0) (fl : z.force l = 0) (fr : z.force r = 0)
    (kn : ∀ s ∈ Ioo l r, 0 ≤ z.k s) :
    ∀ s ∈ Ioo l r, z.k s = K p (x s) ∧ z.force s = FB p (x s) := by
  have diff (s : ℝ) (hs : s ∈ Ioo l r) := comparison_slope z x ha hp rate (xi s hs) (kn s hs) (dx s)
  have cx := continuous_iff_continuousAt.mpr (fun s => (dx s).continuousAt)
  have monotone : MonotoneOn (comparison z x p) (Icc l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc l r) (comparison_continuous z x cx p).continuousOn
    · rw [interior_Icc]
      intro s hs
      obtain ⟨_,d,_,_⟩ := diff s hs
      exact d.differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro s hs
    obtain ⟨_,d,h,_⟩ := diff s hs
    rwa [d.deriv]
  have ml := comparison_zero z x kl fl (by rw [xl,sin_zero]) p
  have mr := comparison_zero z x kr fr (by rw [xr,sin_pi]) p
  intro s hs
  have ev : comparison z x p =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    have lo := monotone (left_mem_Icc.mpr lr.le) (Ioo_subset_Icc_self ht) ht.1.le
    have hi := monotone (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr lr.le) ht.2.le
    exact le_antisymm (hi.trans_eq mr) (ml.symm.trans_le lo)
  obtain ⟨_,d,_,rigid⟩ := diff s hs
  exact rigid (d.unique ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq ev))

end ClosedSimilarity.ExactTurn
#print axioms ClosedSimilarity.ExactTurn.equal_turn_rigidity
