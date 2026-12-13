import Migration.VariationInverse
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric

private theorem split_row (d : (ℝ × ℝ) →L[ℝ] ℝ) (x y : ℝ) :
    d (x,y) = x * d (1,0) + y * d (0,1) := by
  calc
    _ = d (x • (1,0) + y • (0,1)) := by simp
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Triangular differential with a nonzero clock derivative. -/
private def clockRow (d : (ℝ × ℝ) →L[ℝ] ℝ) (hd : d (0,1) ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun z := (z.1,d z)
  invFun z := (z.1,(z.2-z.1*d (1,0))/d (0,1))
  left_inv := by
    rintro ⟨x,y⟩
    refine Prod.ext rfl ?_
    change (d (x,y) - x*d (1,0))/d (0,1) = y
    rw [split_row, add_sub_cancel_left, mul_div_cancel_right₀ _ hd]
  right_inv := by
    rintro ⟨x,y⟩
    refine Prod.ext rfl ?_
    change d (x,(y-x*d (1,0))/d (0,1)) = y
    rw [split_row, div_mul_cancel₀ _ hd, add_sub_cancel]
  map_add' x y := Prod.ext rfl (map_add d x y)
  map_smul' c x := Prod.ext rfl (map_smul d c x)
  continuous_toFun := continuous_fst.prodMk d.continuous
  continuous_invFun := continuous_fst.prodMk
    ((continuous_snd.sub (continuous_fst.mul continuous_const)).div_const _)

/-- A strictly increasing clock with positive time derivative has a jointly
smooth inverse on any open set where the prescribed inverse is interior. -/
theorem smooth_clock_inverse {T c : ℝ → ℝ → ℝ} {H : ℝ} {J : Set (ℝ × ℝ)}
    (openJ : IsOpen J)
    (smooth : ContDiffOn ℝ ∞ (Function.uncurry T) ((univ : Set ℝ) ×ˢ Ioo 0 H))
    (inc : ∀ s, StrictMono (T s))
    (pos : ∀ s, ∀ t ∈ Ioo 0 H, 0 < deriv (T s) t)
    (inv : ∀ z ∈ J, c z.1 z.2 ∈ Ioo 0 H ∧ T z.1 (c z.1 z.2) = z.2) :
    ContDiffOn ℝ ∞ (Function.uncurry c) J := by
  let F := fun z : ℝ × ℝ => (z.1, T z.1 z.2)
  let G := fun z : ℝ × ℝ => (z.1, c z.1 z.2)
  intro y hy
  let z := G y
  have hz : z.2 ∈ Ioo 0 H := (inv y hy).1
  have image : F z = y := Prod.ext rfl (inv y hy).2
  have st : ContDiffAt ℝ ∞ (Function.uncurry T) z :=
    smooth.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _,hz⟩)
  have sf : ContDiffAt ℝ ∞ F z := contDiffAt_fst.prodMk st
  let d := fderiv ℝ (Function.uncurry T) z
  have dt : HasFDerivAt (Function.uncurry T) d z := (st.differentiableAt (by simp)).hasFDerivAt
  have row : HasDerivAt (T z.1) (d (0,1)) z.2 := by
    have dl : HasDerivAt (fun t : ℝ => (z.1,t)) (0,1) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact dt.comp_hasDerivAt z.2 dl
  have nz : d (0,1) ≠ 0 := by rw [← row.deriv]; exact (pos z.1 z.2 hz).ne'
  let e := clockRow d nz
  have der : HasFDerivAt F (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) z := by
    apply ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk dt).congr_fderiv
    exact ContinuousLinearMap.ext fun _ => rfl
  have pre : ∀ᶠ u in 𝓝 z, F u ∈ J := sf.continuousAt (openJ.mem_nhds (image ▸ hy))
  have left : ∀ᶠ u in 𝓝 z, G (F u) = u := by
    filter_upwards [pre] with u hu
    exact Prod.ext rfl ((inc u.1).injective (inv (F u) hu).2)
  have nn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have agree : G =ᶠ[𝓝 (F z)] sf.localInverse der nn :=
    (sf.hasStrictFDerivAt' der nn).localInverse_unique left
  have joint : ContDiffAt ℝ ∞ G y :=
    image ▸ (sf.to_localInverse der nn).congr_of_eventuallyEq agree
  exact (contDiffAt_snd.comp y joint).contDiffWithinAt

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.smooth_clock_inverse

