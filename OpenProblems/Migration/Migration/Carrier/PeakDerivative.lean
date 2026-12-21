import Migration.Carrier.Envelope

/-! # An envelope theorem requiring continuity only on the central slice -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {E : Type} [TopologicalSpace E] {K : Set E} {f : E → ℝ} {g : ℝ → E → ℝ}
  {s : E} {M d : ℝ}

theorem peak_derivative {F : ℝ → E → ℝ} (c : Continuous f)
    (v : ∀ r ∈ K, ContinuousAt (Function.uncurry g) (0,r))
    (e : ∀ t r, F t r = f r + t*g t r)
    (h : IsCompact K) (a : s ∈ K) (w : f s = M) (b : ∀ r ∈ K, f r ≤ M)
    (u : ∀ r ∈ K, f r = M → g 0 r = d) :
    HasDerivAt (peak K F) d 0 := by
  have z : peak K F 0 = M := by
    rw [peak_at a (fun r k => by simp only [e,zero_mul,add_zero,w]; exact b r k),e,w]
    ring
  have j : ContinuousAt (fun t => g t s) 0 :=
    (v s a).comp (f := fun t : ℝ => (t,s)) (x := 0) (continuousAt_id.prodMk continuousAt_const)
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε p
  have l := j.eventually (Metric.ball_mem_nhds _ p)
  filter_upwards [peak_upper p c v h b u,l] with t i r
  have t1 : M + t*d - ε*|t| ≤ F t s := by
    change dist (g t s) (g 0 s) < ε at r
    rw [Real.dist_eq,u s a w] at r
    have y := mul_le_mul_of_nonneg_right r.le (abs_nonneg t)
    rw [← abs_mul,abs_le] at y
    rw [e,w]
    linarith [y.1]
  have t2 : ∀ x ∈ (F t) '' K, x ≤ M + t*d + ε*|t| := by
    rintro x ⟨r',k,rfl⟩
    rw [e]; exact i r' k
  have m : F t s ≤ peak K F t := le_csSup ⟨_,t2⟩ (mem_image_of_mem _ a)
  have n : peak K F t ≤ M + t*d + ε*|t| := csSup_le ⟨_,mem_image_of_mem _ a⟩ t2
  simp only [zero_add,z,smul_eq_mul,Real.norm_eq_abs,abs_le]
  constructor <;> linarith

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.peak_derivative
