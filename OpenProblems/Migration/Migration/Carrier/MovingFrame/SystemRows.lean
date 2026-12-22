import Migration.Carrier.MovingFrame.PhysicalSystem

/-! # Rows on continuous inputs and naturality under time inclusion -/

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

theorem Represents.rows (e : P.Represents (supTimes a b) L) (f : ContinuousData a b)
    (i : Slot) : HasSum (fun j => P.coeff a b i j * raw 2 j f) (get i (L f)) := by
  obtain ⟨X,Y,Z,u,v,w,rfl⟩ := e
  have t := ((u.paths f i).add (v.paths f i)).add (w.paths f i)
  simp only [raw_zero] at t
  simp only [add_apply,map_add]
  exact t.congr_fun fun j => by simp only [coeff,add_mul]

theorem Represents.inc (e : P.Represents (supTimes a b) L)
    (s : P.Represents (massTimes a b) A) (j : Lifts 0 (incl a b) J)
    (f : ContinuousData a b) : A (J f) = J (L f) := by
  obtain ⟨X,Y,Z,u,v,w,rfl⟩ := e
  obtain ⟨H,K,G,m,n,o,rfl⟩ := s
  simp only [add_apply,map_add,u.inclusion m j,v.inclusion n j,
    w.inclusion o j]

theorem diag_represents (u : SpatialMap D (supTimes a b) L) :
    (diagonal D).Represents (supTimes a b) L := by
  obtain ⟨G,p⟩ := (diagonal D).operator_exists (supTimes a b)
  have e : L = G := by
    apply ContinuousLinearMap.ext
    intro f
    apply data_ext
    intro i
    apply (u.action f i).unique
    exact (p.rows f i).congr_fun fun j => by rw [coeff_diag]
  exact e.symm ▸ p

end System

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.System.Represents.rows
#print axioms MigrationGeometry.Carrier.MovingFrame.System.Represents.inc
#print axioms MigrationGeometry.Carrier.MovingFrame.System.diag_represents
