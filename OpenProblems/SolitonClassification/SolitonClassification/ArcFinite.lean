import SolitonClassification.ArcPlane

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {b : B} {f : ℝ → E} {t u K M : ℝ}

theorem Walk.root_bound (d : Walk b f 0 t) (m : |t|≤M)
    (pk : 0≤K) (k : ∀ x, ‖truncate x‖ ≤ zone (f 0) M → |projection b x|≤K) :
    rootLoad (f t) ≤ rootLoad (f 0)+K*M := by
  have a (s) (hs : s∈uIcc 0 t) :
      |f s .v*projection b (f s)/rootLoad (f s)|≤K := by
    have h := k (f s) ((d.sub left_mem_uIcc hs).plane ((segment_abs hs).trans m))
    have p := root_pos (f s)
    rw [abs_div,abs_of_pos p,abs_mul,div_le_iff₀ p,mul_comm K]
    exact mul_le_mul (v_bound _) h (abs_nonneg _) p.le
  have q := control (fun _ h => d.root h) a
  rw [sub_zero] at q
  linarith only [(abs_le.mp q).2,mul_le_mul_of_nonneg_left m pk]

theorem load_bounds (x : E) : |x .v|≤2*rootLoad x ∧ |x .k|≤2*rootLoad x := by
  have p := root_pos x
  refine ⟨by linarith [v_bound x],?_⟩
  have a := root_sq x
  unfold loadSq at a
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x .v),sq_nonneg (x .k^2-1)]

theorem within_cap (x : E) {A D : ℝ} (h : ‖truncate x‖≤A) (g : rootLoad x≤D) :
    ‖x‖≤max A (2*D) := by
  have d := h.trans (le_max_left A (2*D))
  have e := (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ)≤2)).trans (le_max_right A (2*D))
  have k := load_bounds x
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans d)).mpr
  intro i
  have z := (norm_le_pi_norm (truncate x) i).trans d
  cases i
  · exact z
  · exact z
  · exact z
  · exact z
  · rw [Real.norm_eq_abs];exact k.2.trans e
  · rw [Real.norm_eq_abs];exact k.1.trans e

/-- No singularity at finite arclength, also for arbitrary initial
tangents, arbitrary coefficients and backward integration. -/
theorem bounded (b : B) (x : E) (M : ℝ) :
    ∃ R : ℝ, ∀ t, |t|≤M → ∀ y, Reach b x t y → ‖y‖≤R := by
  obtain ⟨K,k⟩ := projected_bound b (zone x M)
  refine ⟨max (zone x M) (2*(rootLoad x+|K| * M)),fun t ht y h => ?_⟩
  obtain ⟨z,rfl,rfl,d⟩ := h
  exact within_cap _ (d.plane ht)
    (d.root_bound ht (abs_nonneg K) (fun a p => (k _ p).trans (le_abs_self K)))

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Walk.root_bound
#print axioms ClosedSimilarity.ShapeMoments.Shooting.bounded
