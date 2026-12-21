import Migration.Carrier.LapForce

/-! # A signed covering of a purely normal elastic flow preserves physical time -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Degree
open Gap Repeat
variable {F : ℝ → ℝ → ℂ} {X Y : ℝ → ℂ} {c x s t T : ℝ} {m n : ℤ}

def covers (c : ℝ) (F : ℝ → ℝ → ℂ) (t : ℝ) := lap c (F t)

theorem signed_evolution {P : (ℝ → ℂ) → ℝ → ℝ} (d : Evolution P T F)
    (r : m ≠ 0) (j : ∀ X x, P (lap m X) x = orientation m * P X (m*x)) :
    Evolution P T (covers m F) := by
  have v : (m:ℝ) ≠ 0 := by exact_mod_cast r
  have c : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (z.1,(m:ℝ)*z.2)) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  refine ⟨d.pos,d.smooth.comp c.contDiffOn (fun _ u => ⟨u.1,mem_univ _⟩),
    fun t u => periodic_lap (d.per t u) _,?_,?_⟩
  · intro t u x
    rw [covers,deriv_lap]
    exact smul_ne_zero v (d.regular t u _)
  intro t u x
  apply (d.law t u (m*x)).congr_deriv
  rw [covers,j,lap_normal,smul_smul,mul_right_comm,orient_unit v,one_mul]

theorem free_laps (d : Evolution freeSpeed T F) (r : m ≠ 0) :
    Evolution freeSpeed T (covers m F) := by
  apply signed_evolution d r
  intro X x
  rw [freeSpeed,lap_force (by exact_mod_cast r : (m:ℝ) ≠ 0),freeSpeed,mul_neg]

end Degree

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Degree.signed_evolution
#print axioms MigrationGeometry.Carrier.Degree.free_laps
