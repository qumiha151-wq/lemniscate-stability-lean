import Migration.Carrier.Macro.RemainderGain

/-! # The diagonal trial solution, its rate term and its exact time derivative -/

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

def trial (i j : Slot) : Data a b →L[ℂ] Paths a b :=
  if i.1=j.1 then D.kernel l j i.2 else 0

def damping (i j : Slot) : Data a b →L[ℂ] Paths a b :=
  if i.1=j.1 then (speed j:ℂ) • D.drag l j i.2 else 0

theorem trial_evolves (i j : Slot) (x : Data a b) :
    Evolves (D.trial l i j x) ((if i=j then x else 0) -
      incl a b (D.damping l i j x)) := by
  by_cases e : i.1 = j.1
  · rw [trial,damping,if_pos e,if_pos e,smul_apply,map_smul]
    have t := D.rate.entry_evolves (direct l) (speed j) (i.2-j.2) x
    have w : (Pi.single 0 1 : ℤ → ℂ) (i.2-j.2) • x = if i=j then x else 0 := by
      by_cases q : i.2=j.2
      · simp [Prod.ext e q]
      simp [Pi.single_eq_of_ne (sub_ne_zero.mpr q),show i ≠ j from
        fun h => q (congrArg Prod.snd h)]
    rw [w] at t
    exact t
  have y : i ≠ j := fun h => e (congrArg Prod.fst h)
  intro t s
  simp [trial,damping,e,y]

theorem trial_trace : EntryBound 0 0 (D.trial l) := by
  apply entry_bound
  intro k
  obtain ⟨M,u,v⟩ := D.kernel_bounds l k
  refine ⟨M,u,fun i j x => ?_⟩
  rw [pow_zero,one_mul,mul_one,trial]
  split
  · exact (v j i.2).1.point x
  simpa using mul_nonneg (u.nn (i.2-j.2)) (norm_nonneg x)

end Law

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Law.trial_evolves
#print axioms MigrationGeometry.Carrier.Macro.Law.trial_trace
