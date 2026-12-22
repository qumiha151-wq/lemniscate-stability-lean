import Migration.Carrier.Departure.PowerResponse

/-! # Existence and uniqueness on the original real periodic cell for all higher amplitude coefficients -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Departure

open Frequency Evolution Evolution.Frozen LongPeriod CellFourier
variable {j m k : ℕ} {f g : ℤ → ℂ} (s : OrderSum wt j f)
  (x : ℝ)

variable (D : JacobiBasis 0)

theorem solve_fast (m : ℕ) (t : Fast f) : Fast (solve D m f) := by
  refine ⟨fun _ => norm_nonneg _,fun k => ?_⟩
  exact (order_lower wt_one (Nat.le_add_right k 4)
    (solve_bound D (j:=k) (t.summable k) m).1).1

theorem unique_real {V W : Jet}
    (a : Function.Periodic V.v (2*π)) (b : Function.Periodic W.v (2*π))
    (e : ∀ x, rate m*V.v x + V.J x = rate m*W.v x + W.J x) : V.v = W.v := by
  let U := V.mix W 1 (-1)
  have r : U.v = 0 := by
    by_contra h
    have s : U.Negative (-rate m) := by
      refine ⟨neg_neg_of_pos (rate_pos _),V.mix_period _ _ a b,h,fun x => ?_⟩
      rw [show U.J x = _ from Jet.mix_J V W 1 (-1) x]
      change _ = _ * (1*V.v x + -1*W.v x)
      linarith [e x]
    obtain ⟨_,B,y,_⟩ := Jet.ground_state
    have u : -rate m = -growth := by simpa only [growth,neg_neg] using s.unique_value y
    linarith [twice m,growth_pos]
  funext x
  have z : 1*V.v x + -1*W.v x = 0 := congrFun r x
  linarith

theorem classical_inverse {g : ℝ → ℝ} (p : Function.Periodic g (2*π))
    (c : ContDiff ℝ ∞ g) (m : ℕ) :
    ∃ V : Jet, Function.Periodic V.v (2*π) ∧ ContDiff ℝ ∞ V.v ∧
      (∀ x, rate m*V.v x + V.J x = g x) ∧
      ∀ W : Jet, Function.Periodic W.v (2*π) → (∀ x, rate m*W.v x + W.J x = g x) → W.v = V.v := by
  obtain ⟨D⟩ := jacobi_basis zero_band
  have b : SmoothCell (fun x => (g x:ℂ)) :=
    ⟨fun x => congrArg Complex.ofReal (p x),Complex.ofRealCLM.contDiff.comp c⟩
  have t := smooth_fast b.cyc b.smooth
  have s : OrderSum wt 0 (cf 0 (fun x => (g x:ℂ))) := t.summable 0
  have u := response_periodic s D m
  have v (x) : rate m*(response s D m).v x + (response s D m).J x = g x := by
    rw [response_eq,realPart,field,series,(smooth_sum b x).tsum_eq,Complex.ofReal_re]
  exact ⟨_,u,Complex.reCLM.contDiff.comp ((solve_fast D m t).smooth zero_band),v,
    fun _ w z => unique_real w u (fun x => (z x).trans (v x).symm)⟩

end Departure

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Departure.solve_fast
#print axioms MigrationGeometry.Carrier.Departure.unique_real
#print axioms MigrationGeometry.Carrier.Departure.classical_inverse
