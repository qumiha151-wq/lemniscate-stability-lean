import Migration.Carrier.PeriodPairing

/-! # Closure of the normalized periodic space and its canonical negative direction -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {a b c d x y f g : ℝ → ℝ} {s t : ℝ}


theorem Balanced.mix (a : Balanced f) (b : Balanced g) (cf : Continuous f)
    (cg : Continuous g) (u v : ℝ) : Balanced (fun s => u * f s + v * g s) := by
  constructor
  · rw [moment_mix ty_cont cf cg,a.1,b.1]; ring
  rw [moment_mix tx_cont cf cg,a.2,b.2]; ring

namespace Jet
variable {V W : Jet}

theorem Centered.mix (h : V.Centered) (j : W.Centered) (u v : ℝ) :
    (V.mix W u v).Centered :=
  ⟨V.mix_period _ _ h.per j.per,h.orth.mix j.orth V.cv W.cv u v⟩

theorem Centered.preimage (h : V.Centered) : ∃ W : Jet, W.Centered ∧ W.J = V.v := by
  obtain ⟨W,_,q,b,e⟩ := inverse_solves V.cv h.per h.orth
  exact ⟨W,⟨q,b⟩,e⟩

theorem bending_centered : bending.Centered := by
  refine ⟨k_period,?_⟩
  change Balanced k
  constructor
  · have d (s : ℝ) : HasDerivAt (fun r => -tx r) (ty s * k s) s := by
      apply (tx_d s).neg.congr_deriv
      ring
    unfold moment
    rw [prim_eq d (ty_cont.mul k_cont),
      show tx (2*π) = tx 0 by simpa only [zero_add] using tx_period 0,sub_self]
  have d (s : ℝ) : HasDerivAt ty (tx s * k s) s := by rw [mul_comm]; exact ty_d s
  unfold moment
  rw [prim_eq d (tx_cont.mul k_cont),
    show ty (2*π) = ty 0 by simpa only [zero_add] using ty_period 0,sub_self]

theorem energy_mix (h : V.Centered) (j : W.Centered) (x y : ℝ) :
    (V.mix W x y).energy =
      x^2 * V.energy + 2*x*y*moment V.v W.J + y^2 * W.energy := by
  change moment (fun s => x*V.v s+y*W.v s) (V.mix W x y).J = _
  rw [funext (V.mix_J W x y),mixed_pair V.cv W.cv V.cJ W.cJ,← V.symmetric h.per j.per]
  change _ = x^2 * moment V.v V.J + 2*x*y*moment V.v W.J + y^2 * moment W.v W.J
  ring

theorem J_mass (V W : Jet) (x y : ℝ) : mass (V.mix W x y).J =
    x^2 * mass V.J + 2*x*y*moment V.J W.J + y^2 * mass W.J := by
  rw [funext (V.mix_J W x y),mass_mix V.cJ W.cJ]

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.bending_centered
#print axioms MigrationGeometry.Carrier.Jet.energy_mix
