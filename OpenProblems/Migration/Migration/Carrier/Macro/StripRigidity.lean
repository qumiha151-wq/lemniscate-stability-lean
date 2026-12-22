import Migration.Carrier.Macro.StripIntegral

/-! # A pointwise rigidity criterion from a periodic inequality with two free ends -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

variable {a b t k : ℝ}


theorem rigidity {E D V W P : ℝ → ℝ → ℝ}
    (u : a ≤ b) (q : 0 < k)
    (e : Continuous (Function.uncurry E)) (d : Continuous (Function.uncurry D))
    (v : Continuous (Function.uncurry V)) (p : Continuous (Function.uncurry P))
    (w : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (W t) (V t x) x)
    (h : ∀ t ∈ Ioo a b, ∀ x, W t (x+2*π) = W t x)
    (g : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun z => E z x) (D t x) t)
    (l : ∀ t ∈ Ioo a b, ∀ x, P t x ≤ D t x + 2*rate a k t*E t x + V t x)
    (n : ∀ t ∈ Ioo a b, ∀ x, 0 ≤ P t x)
    (j : ∀ x, E a x = 0) (o : ∀ x, E b x = 0) (ht : t ∈ Ioo a b) (x : ℝ) :
    P t x = 0 := by
  let y := x+2*π
  have r : x < y := lt_add_of_pos_right x (by positivity)
  let H := fun z => ∫ s in x..y, E z s
  let G := fun z => (∫ s in x..y, D z s) + 2*rate a k z*H z
  have c : Continuous H :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous e continuous_const
  have bnd (z : ℝ) (hz : z ∈ Ioo a b) : (∫ s in x..y, P z s) ≤ G z :=
    integrate_flux r.le (strip_section e z) (strip_section d z) (strip_section v z)
      (strip_section p z) (w z hz) (h z hz x) (l z hz)
  have m : Continuous (factor a k) := by unfold factor; exact (continuous_const.mul (rate_cont _ _)).rexp
  have der (z : ℝ) (hz : z ∈ Ioo a b) :
      HasDerivAt (factor a k * H) (factor a k z * G z) z := by
    have a0 : HasDerivAt H (∫ s in x..y, D z s) z := strip_d e d g r.le hz
    rw [show factor a k z * G z = factor a k z * (2 * rate a k z) * H z +
        factor a k z * (∫ s in x..y, D z s) by unfold G; ring]
    exact (factor_d q a z).mul a0
  have nn (z : ℝ) (hz : z ∈ Ioo a b) : 0 ≤ factor a k z * G z :=
    mul_nonneg (exp_pos _).le ((intervalIntegral.integral_nonneg r.le
      (fun s _ => n z hz s)).trans (bnd z hz))
  have z : factor a k t * G t = 0 :=
    rigid (G:=fun z => factor a k z * G z) u (m.mul c)
      (by simp [H,j]) (by simp [H,o]) der nn ht
  have y0 := (mul_eq_zero.mp z).resolve_left (exp_pos _).ne'
  refine le_antisymm (le_of_not_gt fun pos => ?_) (n t ht x)
  exact ((bnd t ht).trans_eq y0).not_gt
    (intervalIntegral.integral_pos r (strip_section p t).continuousOn
      (fun s _ => n t ht s) ⟨x,left_mem_Icc.mpr r.le,pos⟩)

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.rigidity
