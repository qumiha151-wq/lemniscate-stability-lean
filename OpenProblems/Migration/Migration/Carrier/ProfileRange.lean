import Migration.Carrier.GeometryScaling

/-! # All fast profiles lie in one compact regular set -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Repeat
variable {Z : ℝ → ℂ} {X : ℕ → ℝ → ℂ}

def model (Z : ℝ → ℂ) (n : ℕ) (x : ℝ) := profile Z x (n*x)
def values (Z : ℝ → ℂ) := Function.uncurry (profile Z) '' (cell ×ˢ cell)

theorem compact_values (c : Continuous Z) : IsCompact (values Z) := by
  have u : Continuous N := continuous_const.mul T_smooth.continuous
  have w := (c.comp (continuous_fst (Y := ℝ))).mul
    (T_smooth.continuous.comp continuous_snd)
  have a : Continuous (Function.uncurry (profile Z)) := w.prodMk
    ((c.comp continuous_fst).mul ((Complex.continuous_ofReal.comp
      (k_cont.comp continuous_snd)).mul (u.comp continuous_snd)))
  exact (cell_compact.prod cell_compact).image a

theorem in_values (Z : ℝ → ℂ) (n : ℕ) (x : ℝ) (u : x ∈ cell) :
    model Z n x ∈ values Z := by
  obtain ⟨s,g,e⟩ := (profile_period Z x).exists_mem_Ico period_pos (n*x) 0
  rw [zero_add] at g
  exact ⟨(x,s),⟨u,Ico_subset_Icc_self g⟩,e.symm⟩

theorem regular_values (h : ∀ x, Z x ≠ 0) (p : ℂ × ℂ) (a : p ∈ values Z) : p.1 ≠ 0 := by
  obtain ⟨⟨x,s⟩,_,rfl⟩ := a
  exact norm_pos_iff.mp ((norm_pos_iff.mpr (h x)).trans_eq (velocity_norm Z x s).symm)

theorem minimum (c : Continuous Z) (p : ∀ s, Z s ≠ 0) :
    ∃ z : ℝ, 0 < z ∧ ∀ s ∈ cell, z ≤ ‖Z s‖ := by
  obtain ⟨x,_,j⟩ := cell_compact.exists_isMinOn ⟨0,left_mem⟩ c.norm.continuousOn
  exact ⟨_,norm_pos_iff.mpr (p x),fun _ k => j k⟩

structure Match (Z : ℝ → ℂ) (X : ℕ → ℝ → ℂ) : Prop where
  cont : Continuous Z
  reg : ∀ s, Z s ≠ 0
  smooth : ∀ᶠ n in atTop, ContDiff ℝ 2 (X n)
  near : Close (fun n => fast n (X n)) (model Z)

theorem Match.nonzero (h : Match Z X) :
    ∀ᶠ n in atTop, ∀ s ∈ cell, (fast n (X n) s).1 ≠ 0 := by
  obtain ⟨z,p,a⟩ := minimum h.cont h.reg
  filter_upwards [h.near z p] with n b s u
  intro e
  have v := b s u
  rw [Prod.dist_eq,max_lt_iff,e,dist_zero_right,model,velocity_norm] at v
  exact (a s u).not_gt v.1

end Repeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Repeat.Match.nonzero
