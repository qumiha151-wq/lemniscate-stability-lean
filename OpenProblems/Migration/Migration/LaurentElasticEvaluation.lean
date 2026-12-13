import Migration.LaurentSplitLoad
import Migration.LaurentShapeLoad

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.Laurent
open PhysicalModes
set_option maxHeartbeats 1000000

theorem value_primitive_derivative (p : Series) (u x : ℝ) :
    value (dx (primitive p)) u x = value p u x - coeff (value p u) 0 := by
  let r := fun n : ℤ => if n=0 then (0:ℂ) else 1
  have e : dx (primitive p) = twist r p := by
    ext1 k
    simp only [dx,primitive,twist_apply]
    by_cases hn : k.2=0
    · simp [r,hn]
    have hn' : (k.2:ℂ)≠0 := by exact_mod_cast hn
    have z : Complex.I*(k.2:ℂ)*primitiveSymbol k.2=1 := by
      unfold primitiveSymbol
      push_cast
      field_simp [hn']
      linear_combination -Complex.I_sq
    rw [←mul_assoc,z,show r k.2=1 by simp [r,hn]]
  rw [e,value_twist,coeff_value,value,←Finsupp.sum_sub]
  apply Finsupp.sum_congr
  intro k _
  by_cases hn : k.2=0
  · simp [r,hn,Field.wave]
  · simp [r,hn,Ne.symm hn]

theorem primitive_spec (p : Series) (u : ℝ) :
    MeanPrimitive (value p u) (value (primitive p) u) := by
  refine ⟨?_,?_,fun x => (value_dx _ _ _).congr_deriv (value_primitive_derivative p u x)⟩
  · simpa using value_periodic (primitive p) u 0
  · rw [primitive,coeff_twist]
    simp [primitiveSymbol]

/-- The exact space-time symbol and its scalar stress primitive evaluated
at the same time. The rate polynomial q is the derivative with respect to ξ. -/
theorem elastic_evaluation (h : ℝ) (θ q : Series) (u : ℝ) :
    let v := value (dx θ) u
    let w := value (dx (dx θ)) u
    ∃ P : ℝ → ℂ, MeanPrimitive (fun x => w x ^ 2 - v x ^ 4/2) P ∧
      ∀ x, value (elasticResidual h θ q) u x =
        2*value q u x + h*(value (dx (dx (dx (dx θ)))) u x +
          (5/2)*(v x)^2*w x-v x*P x) := by
  let v := dx θ
  let w := dx v
  let s := convolve v v
  let H := convolve w w - scale (1/2) (convolve s s)
  have e : (fun x => value w u x ^2 - value v u x ^4/2) = value H u := by
    funext x
    simp only [H,s,value_sub,value_scale,value_convolve]
    ring
  refine ⟨value (primitive H) u,?_,?_⟩
  · change MeanPrimitive (fun x => value w u x ^2-value v u x ^4/2) _
    rw [e]
    exact primitive_spec H u
  · intro x
    dsimp only [elasticResidual,H,s,w,v]
    simp only [value_add,value_sub,value_scale,value_convolve]
    ring

end MigrationGeometry.RestartDuhamel.Laurent
#print axioms MigrationGeometry.RestartDuhamel.Laurent.elastic_evaluation
