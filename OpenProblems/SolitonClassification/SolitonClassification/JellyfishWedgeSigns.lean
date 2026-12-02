import SolitonClassification.JellyfishSectorCircle
import SolitonClassification.JellyfishArcStability
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
open Set Complex Real Function
namespace ClosedSimilarity.JellyfishSector

/-- The signs of the two signed seam distances place an actual point
strictly in the first planar wedge. -/
theorem arg_between_seams {φ : ℝ} (hp : 0<φ) {z : ℂ} (lo : 0<z.im)
    (hi : 0 < Real.sin φ*z.re - Real.cos φ*z.im) : z.arg ∈ Ioo 0 φ := by
  have nz : z ≠ 0 := fun e => by simp [e] at lo
  have ap : 0 < z.arg := lt_of_le_of_ne (arg_nonneg_iff.mpr lo.le)
    (fun e => lo.ne' (arg_eq_zero_iff.mp e.symm).2)
  have sn : 0 < Real.sin (φ-z.arg) := by
    rw [Real.sin_sub,cos_arg nz,sin_arg]
    calc 0 < (Real.sin φ*z.re - Real.cos φ*z.im) / ‖z‖ := div_pos hi (norm_pos_iff.mpr nz)
         _ = _ := by ring
  refine ⟨ap,?_⟩
  by_contra! ge
  exact sn.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [arg_le_pi z]))

/-- Angular labels in adjacent or more distant wedges separate their
interiors and the seam images, even when a single arc briefly doubles back
in polar angle. -/
theorem cyclic_angular_injective {n : ℕ} (np : 0<n) {X : Type*}
    (g : AddCircle (n:ℝ) → X) (ang : X → ℝ) {δ : ℝ} (dp : 0<δ)
    (seams : ∀i:Fin n, ang (g ((i.val:ℝ) : AddCircle (n:ℝ))) = (i.val:ℝ)*δ)
    (arcs : ∀(i:Fin n) (t:ℝ),t∈Ioo (0:ℝ) 1 →
      ang (g (↑((i.val:ℝ)+t) : AddCircle (n:ℝ))) ∈ Ioo ((i.val:ℝ)*δ) (((i.val:ℝ)+1)*δ))
    (inj : ∀i:Fin n, InjOn (fun t:ℝ => g (↑((i.val:ℝ)+t) : AddCircle (n:ℝ))) (Icc 0 1)) :
    Injective g := by
  let U := fun i:Fin n => {z:X | ang z ∈ Ioo ((i.val:ℝ)*δ) (((i.val:ℝ)+1)*δ)}
  have step {i j : Fin n} (h : i<j) : ((i.val:ℝ)+1)*δ ≤ (j.val:ℝ)*δ := by
    apply mul_le_mul_of_nonneg_right _ dp.le
    exact_mod_cast (Nat.succ_le_of_lt h : i.val+1 ≤ j.val)
  refine cyclic_sector_injective np g U ?_ arcs ?_ ?_ inj
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro z hi hj
    change ang z ∈ Ioo _ _ at hi hj
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact (hi.2.trans_le (step lt)).not_ge hj.1.le
    · exact (hj.2.trans_le (step gt)).not_ge hi.1.le
  · intro i j eq
    have e := congrArg ang eq
    rw [seams,seams] at e
    have h := (mul_left_inj' dp.ne').mp e
    apply Fin.ext
    exact_mod_cast h
  · intro i j inside
    change ang (g ((i.val:ℝ) : AddCircle (n:ℝ))) ∈ Ioo _ _ at inside
    rw [seams] at inside
    rcases le_or_gt i j with le|gt
    · have bound : (i.val:ℝ)*δ≤(j.val:ℝ)*δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast le) dp.le
      exact inside.1.not_ge bound
    · exact inside.2.not_ge (step gt)

end ClosedSimilarity.JellyfishSector
#print axioms ClosedSimilarity.JellyfishSector.arg_between_seams
#print axioms ClosedSimilarity.JellyfishSector.cyclic_angular_injective
