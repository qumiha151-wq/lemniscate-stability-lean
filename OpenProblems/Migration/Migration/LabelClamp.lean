import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
set_option maxHeartbeats 800000

/-- Smoothly return to the midpoint outside a slightly larger interval.
Positive inputs have positive images under this map. -/
theorem label_clamp_pos {S : ℝ} (hS : 0 < S) {U : Set ℝ} (ho : IsOpen U)
    (hu : Icc 0 S ⊆ U) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ U) ∧ (∀ x, 0 < x → 0 < χ x) ∧
      ∀ x ∈ Icc 0 S, χ =ᶠ[𝓝 x] id := by
  obtain ⟨a,ha,la⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hu (left_mem_Icc.mpr hS.le)))
  obtain ⟨b,hb,rb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hu (right_mem_Icc.mpr hS.le)))
  let d := min a b
  have hd : 0 < d := lt_min ha hb
  let c := S/2
  have hc : 0 < c := half_pos hS
  have cover : Metric.ball c (c+d) ⊆ U := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    dsimp only [c] at hx
    by_cases p : 0 ≤ x
    · by_cases q : x ≤ S
      · exact hu ⟨p,q⟩
      · apply rb
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith : 0 < x-S)]
        linarith [show d ≤ b from min_le_right a b]
    · apply la
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (lt_of_not_ge p)]
      linarith [show d ≤ a from min_le_left a b]
  let β : ContDiffBump c := ⟨c+d/2,c+d,by linarith,by linarith⟩
  refine ⟨fun x => β x * (x-c) + c,
    (β.contDiff.mul (contDiff_id.sub contDiff_const)).add contDiff_const, ?_, ?_, ?_⟩
  · intro x
    apply cover
    rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_right,abs_mul,abs_of_nonneg β.nonneg]
    rcases lt_or_ge (dist x c) (c+d) with near|far
    · rw [Real.dist_eq] at near
      exact (mul_le_of_le_one_left (abs_nonneg _) β.le_one).trans_lt near
    · rw [β.zero_of_le_dist far,zero_mul]
      exact add_pos hc hd
  · intro x hx
    rcases le_total c x with h|h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg β.nonneg (sub_nonneg.mpr h)) hc
    · have q := mul_le_mul_of_nonneg_right (β.le_one (x := x)) (sub_nonneg.mpr h)
      linarith only [q,hx]
  · intro x hx
    have m : x ∈ Metric.ball c β.rIn := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      change -(c + d/2) < x - c ∧ x - c < c + d/2
      dsimp only [c]
      constructor <;> linarith [hx.1,hx.2]
    filter_upwards [β.eventuallyEq_one_of_mem_ball m] with y hy
    simp only [hy,Pi.one_apply,one_mul,sub_add_cancel,id_eq]

theorem label_clamp {S : ℝ} (hS : 0 < S) {U : Set ℝ} (ho : IsOpen U)
    (hu : Icc 0 S ⊆ U) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ U) ∧ ∀ x ∈ Icc 0 S, χ =ᶠ[𝓝 x] id := by
  obtain ⟨χ,sm,h,_,eq⟩ := label_clamp_pos hS ho hu
  exact ⟨χ,sm,h,eq⟩

variable {S : ℝ} {f : ℝ → ℝ → ℝ} {ρ t : ℝ → ℝ}

/-- Positivity of the time needs to persist only slightly to the right
of the upper endpoint. The value at zero is unchanged. -/
theorem label_extend_time (hS : 0 < S) (sf : ContDiff ℝ ∞ (Function.uncurry f))
    (sr : ContDiff ℝ ∞ ρ) (nc : ∀ a ∈ Icc 0 S, ∃ x y, f a x ≠ f a y)
    (hr : ∀ a ∈ Icc 0 S, 0 < ρ a) (ct : ContinuousAt t S)
    (ht : ∀ s ∈ Ioc 0 S, 0 < t s) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ s, ∃ x y, f (χ s) x ≠ f (χ s) y) ∧
      (∀ s, 0 < ρ (χ s)) ∧ (∀ s, 0 < s → 0 < t (χ s)) ∧
      ∀ s ∈ Icc 0 S, χ =ᶠ[𝓝 s] id := by
  have cf (x : ℝ) : Continuous (fun s => f s x) :=
    sf.continuous.comp (continuous_id.prodMk continuous_const)
  let N := {a | ∃ x y, f a x ≠ f a y}
  have on : IsOpen N := by
    apply isOpen_iff_mem_nhds.mpr
    rintro a ⟨x,y,h⟩
    filter_upwards [(isOpen_ne_fun (cf x) (cf y)).mem_nhds h] with s hs
    exact ⟨x,y,hs⟩
  obtain ⟨l,r,mem,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ct (Ioi_mem_nhds (ht S ⟨hS,le_rfl⟩)))
  have op := (on.inter (isOpen_lt (continuous_const (y := (0:ℝ))) sr.continuous)).inter
    (isOpen_Iio (a := r))
  obtain ⟨χ,sm,h,hp,eq⟩ := label_clamp_pos hS op
    (fun a ha => ⟨⟨nc a ha,hr a ha⟩,ha.2.trans_lt mem.2⟩)
  refine ⟨χ,sm,fun s => (h s).1.1,fun s => (h s).1.2, ?_,eq⟩
  intro s hs
  rcases le_or_gt (χ s) S with le|gt
  · exact ht _ ⟨hp s hs,le⟩
  · exact sub ⟨mem.1.trans gt,(h s).2⟩

theorem label_extend (hS : 0 < S) (sf : ContDiff ℝ ∞ (Function.uncurry f))
    (sr : ContDiff ℝ ∞ ρ) (nc : ∀ a ∈ Icc 0 S, ∃ x y, f a x ≠ f a y)
    (hr : ∀ a ∈ Icc 0 S, 0 < ρ a) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ s, ∃ x y, f (χ s) x ≠ f (χ s) y) ∧
      (∀ s, 0 < ρ (χ s)) ∧ ∀ s ∈ Icc 0 S, χ =ᶠ[𝓝 s] id := by
  obtain ⟨χ,sm,nc',hr',_,eq⟩ := label_extend_time hS sf sr nc hr (t := fun _ => 1)
    continuousAt_const (fun _ _ => zero_lt_one)
  exact ⟨χ,sm,nc',hr',eq⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.label_clamp
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.label_extend_time
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.label_extend

