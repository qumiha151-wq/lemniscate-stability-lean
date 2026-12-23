import Migration.Carrier.MaterialPhase.AutomaticFlux

/-! # Pin the full background at one turn and transfer weighted corrections to shrinking histories -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MaterialPhase

section
open Correction SlowHeat
variable {Φ : Correction.Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open MaterialPhase.Chart Modulation
variable {U V : ℝ → ℝ → ℝ}
variable {τ : ℝ}
open Orbit NormalFlow EvenHeat
variable {A : Correction.Setup} {v : Correction.Path} {C N κ : ℝ} {p : ℕ}

theorem even_budget {u : ℝ → ℝ} (h : EvenHeat.Regular u) (J : ℕ) (t q : ℝ) :
    |EvenHeat.field u J 0 0 t q| ≤ ∑' i, EvenHeat.majorant u J 0 0 i := by
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (h.sum J 0 0 t q).norm).trans
    (Summable.tsum_le_tsum (fun i => term_le u J 0 0 i t q)
      (h.sum J 0 0 t q).norm (h.major J 0 0))

theorem background_pin (A : Correction.Setup) :
    ∃ K : ℝ, ∀ t≤0, |(A.input t 0).y + (A.input t 0).w| ≤ K := by
  refine ⟨(A.F.fast_y 0).choose * |A.l| * A.N⁻¹ +
    ((∑' i, EvenHeat.majorant A.first A.J 0 0 i) +
      (∑' i, EvenHeat.majorant A.other A.J 0 0 i)),?_⟩
  intro t b
  apply (abs_add_le _ _).trans
  apply add_le_add
  · exact fast_bound (F:=A.F) A.F.fast_y A.l A.window.pulse A.window.large
      (inv_nonneg.mpr A.window.pos.le) b 0
  · change |A.heat 0 t 0 + A.S.U A.e A.D t 0| ≤ _
    rw [show A.S.U A.e A.D t 0 = 0 by simp [Band.U],add_zero,Correction.Setup.heat]
    exact (abs_add_le _ _).trans
      (add_le_add (even_budget A.first_reg _ _ _) (even_budget A.other_reg _ _ _))

theorem correction_pin (A : Correction.Setup)
    (c : ∃ K : ℝ, ∀ᶠ t in atBot, |(v t 0).Y| ≤ K) : Pinned (Correction.total A v) := by
  obtain ⟨D,q⟩ := background_pin A
  obtain ⟨K,a⟩ := c
  refine ⟨D+K,?_⟩
  filter_upwards [a,eventually_le_atBot 0] with t u b
  refine ⟨0,?_⟩
  change |(A.input t 0).y + (A.input t 0).w + scale t * (v t 0).Y| ≤ _
  exact (abs_add_le _ _).trans (add_le_add (q t b) ((scaled_le b _).trans u))

end

/-! ## Shrinking phase histories from the weighted correction equations -/

section
open Correction SlowHeat
variable {Φ : Correction.Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open MaterialPhase.Chart Modulation
variable {U V : ℝ → ℝ → ℝ}
variable {τ : ℝ}
open Orbit NormalFlow EvenHeat
variable {A : Correction.Setup} {v : Correction.Path} {C N κ : ℝ} {p : ℕ}

/-- Topological and interior regularity of a correction. No flux regularity
beyond the equations is imposed. Only the first turn needs a height bound. -/
structure RegularCorrection (A : Correction.Setup) (v : Correction.Path) : Prop where
  equation : Solves A v
  quotient : ∀ t≤0, Continuous (fun q => (v t q).r)
  periodic : ∀ t<0, Function.Periodic (fun q => (v t q).B) (2*π)
  height : SmoothPast (Correction.total A v).y
  strain : SmoothPast (Correction.total A v).b
  bounded : ∃ K : ℝ, ∀ᶠ t in atBot, |(v t 0).Y| ≤ K

namespace RegularCorrection
variable (z : RegularCorrection A v)
include z

theorem periodic_strain (b : t<0) :
    Function.Periodic ((Correction.total A v).b t) (2*π) := by
  have y : Function.Periodic (A.F.B A.l A.N t) (2*π) := by
    simpa only [Nat.cast_ofNat] using (A.F.B_symm A.gain A.large t).period.nat_mul 2
  intro q
  change A.F.B A.l A.N t (q+2*π) + scale t * (v t (q+2*π)).B =
    A.F.B A.l A.N t q + scale t * (v t q).B
  rw [y q,show (v t (q+2*π)).B = (v t q).B from z.periodic t b q]

theorem interior (s : Correction.Safe A v) : Interior (Correction.total A v) :=
  (Chart.from_solution z.equation s z.quotient).interior
    z.height z.strain (fun _ b => z.periodic_strain b)

theorem shrinking (s : Correction.Safe A v) (r : τ<0) :
    Shrinking (flow (Correction.total A v) τ) 0 :=
  (z.interior s).shrinking r (correction_pin A z.bounded)

end RegularCorrection

theorem shrinking_of_bounds (F : Pulse.Family) (a : 0<κ) (c : 0≤C) (p : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ A : Correction.Setup, A.F=F → A.N=N → A.κ=κ →
      ∀ v : Correction.Path, Weighted A v C p → RegularCorrection A v →
        ∀ τ<0, Shrinking (flow (Correction.total A v) τ) 0 := by
  filter_upwards [weighted_safe F a c p] with N w
  exact fun A f n k v h z _ r => z.shrinking (w A f n k v h) r

end

end MaterialPhase

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MaterialPhase.background_pin
#print axioms MigrationGeometry.Carrier.MaterialPhase.correction_pin
#print axioms MigrationGeometry.Carrier.MaterialPhase.RegularCorrection.interior
#print axioms MigrationGeometry.Carrier.MaterialPhase.shrinking_of_bounds
