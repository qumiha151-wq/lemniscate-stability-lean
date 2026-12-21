import Migration.Carrier.UniformEmbedding

/-! # Stability under a C1 restart and the order of the two smallness choices -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Chord
variable {E : Type} [TopologicalSpace E] {Y Z : E → ℝ → ℂ} {D : ℝ}
  {s t r h : ℝ} {i : E}
variable {X : ℝ → ℂ} {n C ε m : ℝ}

theorem Separation.speed (b : Separation X n m) (q : 0 < n) (v : Differentiable ℝ X)
    (s : ℝ) : m ≤ ‖deriv X s‖ := by
  have f := hasDerivAt_iff_tendsto_slope_zero.mp (v s).hasDerivAt
  apply ge_of_tendsto (f.norm.mono_left (nhdsGT_le_nhdsNE (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds (mul_pos q pi_pos) : ∀ᶠ t in 𝓝 (0:ℝ), t < n*π).filter_mono
      nhdsWithin_le_nhds] with t a c
  change 0 < t at a
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos a,le_inv_mul_iff₀ a,mul_comm]
  exact b s t ⟨a.le,c.le⟩

theorem Separation.stable {W : ℝ → ℂ} (b : Separation X n m)
    (u : Differentiable ℝ X) (v : Differentiable ℝ W)
    (e : ∀ s, ‖deriv W s - deriv X s‖ ≤ ε) : Separation W n (m-ε) := by
  intro s t k
  have y := estimate (s := s) k.1 (fun x => (v x).hasDerivAt) (fun x => (u x).hasDerivAt)
    (fun x _ => e x)
  linarith [b s t k]

variable [CompactSpace E] [Nonempty E]

theorem Family.choices (u : Family Y Z π) (c : 0 ≤ C) :
    ∃ δ₀ R b : ℝ, 0 < δ₀ ∧ 0 < R ∧ 0 < b ∧
      ∀ δ ≤ δ₀, ∀ n ≥ R, ∀ i X, Fit (Y i) (Z i) X n C (C*(δ+1/n)) →
        Separation X n b ∧ (∀ s, b ≤ ‖deriv X s‖) ∧
        ∀ s, InjOn X (Ico s (s+2*(n*π))) := by
  obtain ⟨η,R,b,p,q,r,k⟩ := u.embedding c
  let a := η/(2*(C+1))
  have g : 0 < a := by unfold a; positivity
  refine ⟨a,max R a⁻¹,b,g,lt_of_lt_of_le q (le_max_left _ _),r,?_⟩
  intro δ v n h i X f
  have j : 1/n ≤ a := by
    rw [one_div,inv_le_comm₀ f.pos g]
    exact (le_max_right _ _).trans h
  have l : C*(δ+1/n) ≤ η := by
    have d : a * (2*(C+1)) = η := div_mul_cancel₀ _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left (add_le_add v j) c]
  have d := k n ((le_max_left _ _).trans h) i X
    ⟨f.pos,f.per,f.diff,f.position,fun s => (f.slope s).trans l⟩
  exact ⟨d.1,d.1.speed f.pos f.diff,d.2⟩

end Chord

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Chord.Separation.stable
#print axioms MigrationGeometry.Carrier.Chord.Family.choices
