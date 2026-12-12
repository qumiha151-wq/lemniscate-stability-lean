import LengthGrowth.ActualFlow.EdgeInitial
import LengthGrowth.ActualFlow.EdgeUnweight

/-! The time-slice operators are real-linear and uniformly bounded.
They act on the real part of arbitrary forcing and recover every real input. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Edge
set_option maxHeartbeats 750000

variable {V : Submodule ℂ Jet} {A : V →L[ℂ] H} {η : ℝ}

def realLoad : Forcing →L[ℝ] Forcing := realH.compLpL 2 half

theorem realLoad_ae (g : Forcing) : ⇑(realLoad g) =ᵐ[half] (fun t => realH (g t)) :=
  realH.coeFn_compLp g

theorem realLoad_eq {g : Forcing} (h : ∀ᵐ t ∂half, realH (g t) = g t) : realLoad g = g :=
  Lp.ext ((realLoad_ae g).trans h)

theorem realLoad_real (g : Forcing) : ∀ᵐ t ∂half, realH (realLoad g t) = realLoad g t := by
  filter_upwards [realLoad_ae g] with t ht
  rw [ht,realH_realH]

theorem LowTrace.add {p q : Time V} {U W : ℝ → Fin 3 → H}
    (h : LowTrace p U) (k : LowTrace q W) : LowTrace (p+q) (U+W) := by
  refine ⟨h.1.add k.1,?_⟩
  filter_upwards [h.2,k.2,Lp.coeFn_add p q] with t ht kt et
  intro i
  rw [et,Pi.add_apply,Pi.add_apply,Pi.add_apply,ht,kt]
  rfl

theorem LowTrace.smul {p : Time V} {U : ℝ → Fin 3 → H}
    (h : LowTrace p U) (r : ℝ) : LowTrace (r • p) (r • U) := by
  refine ⟨continuous_const.smul h.1,?_⟩
  filter_upwards [h.2,Lp.coeFn_smul r p] with t ht et
  intro i
  rw [et,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,ht]
  rfl

structure Chart (A : V →L[ℂ] H) (η : ℝ) where
  P : Forcing →L[ℝ] Time V
  Q : Forcing →L[ℝ] Time H
  U : ℝ → Forcing →L[ℝ] (Fin 3 → H)
  eq : ∀ g, Response A η (realLoad g) (P g) (Q g)
  trace : ∀ g, LowTrace (P g) (fun t => U t g)
  bound : ∀ t, ‖U t‖ ≤ ‖Q‖ + (1 + |η|) * ‖P‖

theorem Solves.chart [CompleteSpace V] (h : Solves A η) (green : Green V) :
    Nonempty (Chart A η) := by
  obtain ⟨P₀,Q₀,he⟩ := h
  let P := P₀.comp realLoad
  let Q := Q₀.comp realLoad
  have hz (g : Forcing) : Response A η (realLoad g) (P g) (Q g) :=
    he _ (realLoad_real g)
  choose U hu hb using fun g => (hz g).h2 green
  let T (t : ℝ) : Forcing →ₗ[ℝ] (Fin 3 → H) := {
    toFun := fun g => U g t
    map_add' := by
      intro f g
      have e := hu (f+g)
      rw [map_add] at e
      exact congrFun (e.unique ((hu f).add (hu g))) t
    map_smul' := by
      intro r f
      have e := hu (r • f)
      rw [map_smul] at e
      exact congrFun (e.unique ((hu f).smul r)) t }
  let C := ‖Q‖ + (1 + |η|) * ‖P‖
  have hn (t : ℝ) (g : Forcing) : ‖T t g‖ ≤ C * ‖g‖ := by
    unfold C
    rw [add_mul,mul_assoc]
    exact (hb g t).trans (add_le_add (Q.le_opNorm g)
      (mul_le_mul_of_nonneg_left (P.le_opNorm g) (by positivity)))
  refine ⟨P,Q,fun t => (T t).mkContinuous C (hn t),hz,hu,fun t => ?_⟩
  exact ((T t).mkContinuous C (hn t)).opNorm_le_bound (by positivity) (hn t)

end LengthGrowth.RotatingFront.Rows.Edge

#print axioms LengthGrowth.RotatingFront.Rows.Edge.Solves.chart
