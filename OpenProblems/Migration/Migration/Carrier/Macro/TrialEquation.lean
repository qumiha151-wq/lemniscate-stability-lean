import Migration.Carrier.Macro.PrincipalProduct

/-! # Compute every column of the parametrix defect in the actual spatial matrix -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ}

namespace Law
variable (D : Law a b d)
variable (l : a ≤ b)

theorem trial_row (i j : Slot) (x : Data a b) :
    HasSum (fun n => D.matrix i (j.1,n) * D.kernel l j n x)
      (D.remainder l i j x - D.damping l i j x) := by
  apply ((D.remainder_sum l i j x).sub (D.damping_sum l i j x)).congr_fun
  intro n
  rw [D.gap_eq,add_mul,add_sub_cancel_right]

theorem trial_spatial (i j : Slot) (x : Data a b) :
    HasSum (fun r => D.matrix i r * D.trial l r j x)
      (D.remainder l i j x - D.damping l i j x) := by
  let g : ℤ → Slot := fun n => (j.1,n)
  have t : Function.Injective g := fun m n q => congrArg Prod.snd q
  apply (t.hasSum_iff _).mp
  · apply (D.trial_row l i j x).congr_fun
    intro n
    simp [Function.comp,g,trial]
  intro r hr
  have p : r.1 ≠ j.1 := fun e => hr ⟨r.2,Prod.ext e.symm rfl⟩
  rw [trial,if_neg p,zero_apply,mul_zero]

theorem trial_identity (i j : Slot) (x : Data a b) :
    Evolves (D.trial l i j x)
      ((if i=j then x else 0) - incl a b (D.remainder l i j x) +
        incl a b (∑' r, D.matrix i r * D.trial l r j x)) := by
  rw [(D.trial_spatial l i j x).tsum_eq,map_sub,← add_sub_assoc,sub_add_cancel]
  exact D.trial_evolves l i j x

end Law

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Law.trial_spatial
#print axioms MigrationGeometry.Carrier.Macro.Law.trial_identity
