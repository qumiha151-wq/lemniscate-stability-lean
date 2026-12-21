import Migration.Carrier.DiagonalPath

/-! # Uniform smooth estimates of arbitrary scalar multiples along the physical diagonal -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : CellPoint → F} {J : Set ℝ} {δ e : ℝ}

theorem diagonal_bound (c : IsCompact J) (d : ∀ p ∈ slab J δ, ContDiffAt ℝ ∞ f p)
    (r : ∀ e, Repeats (fun q => f (e,q))) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ e ∈ Icc (-δ) δ, ∀ t ∈ J, ∀ x u : ℝ,
      ‖iteratedDeriv k (fun y => u • f (e,y,t,e*y)) x‖ ≤ C*|u| := by
  have l : IsCompact (slab J δ ×ˢ ({0} : Set ℝ)) :=
    (isCompact_Icc.prod (compact_box c)).prod isCompact_singleton
  have j : ∀ q ∈ slab J δ ×ˢ ({0} : Set ℝ),
      ContDiffAt ℝ ∞ (Function.uncurry (localPath f)) q := by
    rintro ⟨p,s⟩ ⟨hp,hs⟩
    obtain rfl := mem_singleton_iff.mp hs
    exact path_smooth (d _ hp)
  obtain ⟨M,b⟩ := parameter_bound l j k
  refine ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro e he t ht x u
  obtain ⟨q,hq,a⟩ := (path_repeat (r e)).pick ht x (e*x)
  have w : (fun s => u • f (e,x+s,t,e*(x+s))) = u • localPath f (e,q) := by
    rw [← a]
    funext s
    exact congrArg (u • ·) (path_shift f e t x s).symm
  have v : ContDiffAt ℝ ∞ (localPath f (e,q)) 0 :=
    (path_smooth (d _ ⟨he,hq⟩)).comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  have z := congrFun (iteratedDeriv_comp_const_add k (fun y => u • f (e,y,t,e*y)) x) 0
  simp only [add_zero] at z
  rw [← z,w,iteratedDeriv_const_smul (v.of_le (WithTop.coe_le_coe.mpr
    (show (k : ℕ∞) ≤ ⊤ from le_top))),norm_smul,Real.norm_eq_abs,mul_comm,
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact mul_le_mul_of_nonneg_right ((b ((e,q),0) ⟨⟨he,hq⟩,rfl⟩).trans
    (le_max_right _ _)) (abs_nonneg _)

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.diagonal_bound
