import Migration.Carrier.AngleExtremes

/-! # Differentiating the full width without following moving extrema -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {a b c d x y f g : ℝ → ℝ} {s t : ℝ}

theorem width_derivative {F G : ℝ → ℝ → ℝ}
    (v : ∀ r, ContinuousAt (Function.uncurry G) (0,r))
    (e : ∀ t r, F t r = heading r + t * G t r)
    (p : Function.Periodic (G 0) (2*π)) :
    HasDerivAt (fun t => width (F t)) (G 0 π - G 0 0) 0 := by
  apply peak_derivative (K := cell ×ˢ cell) (s := (π,0)) (M := π)
    (f := fun z => heading z.1 - heading z.2)
    (F := fun t z => F t z.1 - F t z.2) (g := fun t z => G t z.1 - G t z.2)
  · exact (heading_smooth.continuous.comp continuous_fst).sub
      (heading_smooth.continuous.comp continuous_snd)
  · intro z _
    have h := (v z.1).comp (f := fun u : ℝ × ℝ × ℝ => (u.1,u.2.1)) (x := (0,z))
      (continuous_fst.prodMk continuous_snd.fst).continuousAt
    have k := (v z.2).comp (f := fun u : ℝ × ℝ × ℝ => (u.1,u.2.2)) (x := (0,z))
      (continuous_fst.prodMk continuous_snd.snd).continuousAt
    exact h.sub k
  · intro t r
    rw [e,e]; ring
  · exact cell_compact.prod cell_compact
  · exact ⟨middle_mem,left_mem⟩
  · simp only [heading_zero,heading_pi]; ring
  · intro r _
    linarith [(heading_bounds r.1).2,(heading_bounds r.2).1]
  intro z k h
  have a := (heading_bounds z.1).2
  have b := (heading_bounds z.2).1
  have u := theta_max k.1 (by linarith)
  have w := theta_min k.2 (by linarith)
  rw [u]
  rcases w with l|l
  · rw [l]
  rw [l,show G 0 (2*π) = G 0 0 by simpa only [zero_add] using p 0]

theorem eventually_decreases {d : ℝ} (h : HasDerivAt f d 0) (n : d < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t < f 0 := by
  have k := hasDerivAt_iff_tendsto_slope_zero.mp h
  filter_upwards [(k.mono_left (nhdsGT_le_nhdsNE 0)).eventually (gt_mem_nhds n),
    self_mem_nhdsWithin] with t e p
  change 0 < t at p
  simp only [zero_add,smul_eq_mul] at e
  exact sub_neg.mp (neg_of_mul_neg_right e (inv_pos.mpr p).le)

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.width_derivative
#print axioms MigrationGeometry.Carrier.eventually_decreases
