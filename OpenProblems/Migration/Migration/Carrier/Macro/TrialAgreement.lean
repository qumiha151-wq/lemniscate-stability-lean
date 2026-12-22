import Migration.Carrier.Macro.DoubleRemainder

/-! # The weighted spatial trial and its continuous trace agree on continuous data -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ} {D : Law a b d}
  {L K P : ContinuousData a b →L[ℂ] ContinuousData a b}
  {l : a ≤ b}

variable {A B M H : IntegralData a b →L[ℂ] IntegralData a b}
  {U Y : IntegralData a b →L[ℂ] ContinuousData a b}
  {J : ContinuousData a b →L[ℂ] IntegralData a b}
  {Z : ContinuousData a b →L[ℂ] ContinuousData a b}

variable {T : Slot → Slot → Data a b →L[ℂ] Paths a b}

theorem agree_trace (p : Weighted 2 0 P (scaled (supScale a b) T))
    (u : Assembles U T) (j : Lifts 0 (incl a b) J)
    (z : Lifts 2 (ContinuousLinearMap.id ℂ (Paths a b)) Z)
    (x : ContinuousData a b) : U (J x) = Z (P x) := by
  apply data_ext
  intro i
  rw [z,ContinuousLinearMap.id_apply]
  apply (u.row (J x) i).unique
  exact (p.row x i).congr_fun fun r => by rw [j.plain,raw_zero]; rfl

theorem agree_weight (p : Weighted 2 0 P (scaled (supScale a b) T))
    (b0 : Weighted 2 0 B (scaled (massScale a b) T)) (j : Lifts 0 (incl a b) J)
    (x : ContinuousData a b) : B (J x) = J (P x) := by
  apply raw_ext 2
  intro i
  rw [j.raw_map]
  apply (b0.row _ _).unique
  apply ((incl a b).hasSum (p.row x i)).congr_fun
  intro r
  rw [raw_zero,raw_zero,j.plain]
  rfl

def twice {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (P : E →L[ℂ] F) (K : E →L[ℂ] E) (Q : G →L[ℂ] F) (T : E →L[ℂ] G) :=
  P.comp (1+K) + Q.comp T

theorem twice_apply {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (P : E →L[ℂ] F) (K : E →L[ℂ] E) (Q : G →L[ℂ] F) (T : E →L[ℂ] G) (x : E) :
    twice P K Q T x = P (x+K x) + Q (T x) := rfl

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.agree_trace
#print axioms MigrationGeometry.Carrier.Macro.agree_weight
