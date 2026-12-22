import Migration.Carrier.MovingFrame.EigenvectorTest

/-! # A smooth orthogonal diagonalization gives the three free-end estimates -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingFrame

open Frequency Evolution Macro
variable {a b d : ℝ} {w : ℤ → ℂ} {p k r : ℕ}

variable {M : Mat} {q : ℕ} {L : ContinuousData a b →L[ℂ] ContinuousData a b}
  {A : IntegralData a b →L[ℂ] IntegralData a b}
  {J : ContinuousData a b →L[ℂ] IntegralData a b}

variable {P : System} {F : Frame a b d}
  {U Z X Y : ContinuousData a b →L[ℂ] ContinuousData a b}
  {H : IntegralData a b →L[ℂ] ContinuousData a b}
  {T B W : IntegralData a b →L[ℂ] IntegralData a b}

def transpose (R : Mat) : Mat := fun i j => R j i

theorem orthogonal_inverse (l : a < b) (R : Mat) {c : ℝ × ℝ → ℝ} (k : Rate c a b d)
    (o : ∀ t ∈ Icc a b, ∀ x i j, (R i false).atTime t x * (R j false).atTime t x +
      (R i true).atTime t x * (R j true).atTime t x = if i=j then 1 else 0)
    (e : ∀ t ∈ Icc a b, ∀ x v, act P.A t x v =
      act R t x (fun i => (Macro.sign i : ℂ) * c (t,x) * act (transpose R) t x v i)) :
    ∃ (G : Solver P a b) (C : ℝ), 0 ≤ C ∧ G.Bounds C := by
  let F : Frame a b d := ⟨R,transpose R,c,k⟩
  have m (t : ℝ) (s : t ∈ Icc a b) (x : ℝ) (v : Vec) :
      act R t x (act (transpose R) t x v) = v := by
    funext i
    have p := o t s x i false
    have q := o t s x i true
    cases i <;> simp only [Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at p q <;>
      simp only [act,transpose] <;> linear_combination v false * p + v true * q
  have z : F.Diagonalizes P := by
    refine ⟨m,fun t s x v => ?_⟩
    have n : act (transpose R) t x (act R t x v) = v := by
      have sur : Function.Surjective (act R t x) := fun w => ⟨_,m t s x w⟩
      have inj : Function.Injective (act R t x) := by
        let L : Vec →ₗ[ℂ] Vec := ⟨⟨act R t x,act_add R t x⟩,fun z w => by
          funext i
          simp only [act,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
          ring⟩
        exact (LinearMap.injective_iff_surjective (f:=L)).mpr sur
      exact inj (m t s x _)
    change act P.A t x (act R t x v) = _
    rw [e t s,n]
    exact congrArg (act R t x) (funext fun i => (F.leading_columns P t x v i).symm)
  exact z.free_estimates l

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.orthogonal_inverse
