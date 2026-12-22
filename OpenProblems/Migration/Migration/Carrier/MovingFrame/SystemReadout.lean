import Migration.Carrier.MovingFrame.SystemRows

/-! # The physical differential operator on continuous and integrable data -/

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

namespace System

variable {P : System} {D : Law a b d}

theorem Represents.physical (e : P.Represents (supTimes a b) L) (l : a ≤ b)
    (f : ContinuousData a b) {t : ℝ} (ht : t ∈ Icc a b) (x : ℝ) :
    vector l 0 0 (L f) t x = P.action t x (vector l 2 0 f t x)
      (vector l 2 1 f t x) (vector l 2 2 f t x) := by
  obtain ⟨X,Y,Z,u,v,w,rfl⟩ := e
  simp only [add_apply,vector_add,u.physical l f le_rfl ht,v.physical l f (by decide) ht,
    w.physical l f (by decide) ht,action]

theorem Represents.trace_rows (s : P.Represents (massTimes a b) A)
    {f : IntegralData a b} {y : ContinuousData a b}
    (j : ∀ i, raw 2 i f = incl a b (get i y)) (i : Slot) :
    HasSum (fun n => incl a b (P.coeff a b i n * get n y)) (get i (A f)) := by
  obtain ⟨X,Y,Z,u,v,w,rfl⟩ := s
  have z := ((u.row f i).add (v.row f i)).add (w.row f i)
  simp only [raw_zero] at z
  simp only [add_apply,map_add]
  apply z.congr_fun
  intro n
  simp only [j,coeff,add_mul,map_add]
  symm
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (timeMul_incl _ _) (timeMul_incl _ _))
    (timeMul_incl _ _)

end System

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.System.Represents.physical
#print axioms MigrationGeometry.Carrier.MovingFrame.System.Represents.trace_rows
