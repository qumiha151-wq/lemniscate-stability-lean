import Migration.Carrier.ModulatedRows

/-! # The two-scale placement has exactly the required spatial jet -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y Z A B : ℝ → ℂ} {ε x : ℝ}

def data (ε : ℝ) (Z A B : ℝ → ℂ) (x a : ℝ) (V W : ℂ) : Scale where
  z := Z a
  a := A a
  f := row₀ B x a
  g := row₁ ε B x a
  b := B a + row₂ ε B x a
  c := (ε:ℂ) * deriv B a + row₃ ε B x a
  V := V
  W := W

theorem modulation_smooth (ε : ℝ) (c : ContDiff ℝ ∞ Z) (d : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (modulation ε Z B) :=
  (c.comp (contDiff_const.mul contDiff_id)).add
    (contDiff_const.mul (shape_smooth.mul (d.comp (contDiff_const.mul contDiff_id))))

theorem jet (ε x : ℝ) (g : ∀ y, HasDerivAt Z (A y) y)
    (b : ∀ y, HasDerivAt A (B y) y) (d : ContDiff ℝ ∞ B) (V W : ℂ) :
    (data ε Z A B x (ε*x) V W).Matches ε (modulation ε Z B) x := by
  have s (t : ℝ) : HasDerivAt (modulation ε Z B)
      ((ε:ℂ) * (A (ε*t) + (ε:ℂ)*row₁ ε B t (ε*t))) t := by
    apply ((slow_d (ε:=ε) (x:=t) (g _)).add ((row₀_d d ε t).const_mul ((ε:ℂ)^2))).congr_deriv
    ring
  have q (t : ℝ) : HasDerivAt (deriv (modulation ε Z B))
      ((ε:ℂ)^2 * (B (ε*t) + row₂ ε B t (ε*t))) t := by
    rw [funext fun u => (s u).deriv]
    apply (((slow_d (ε:=ε) (x:=t) (b _)).add
      ((row₁_d d ε t).const_mul (ε:ℂ))).const_mul (ε:ℂ)).congr_deriv
    ring
  refine ⟨rfl,(s x).deriv,(q x).deriv,?_⟩
  rw [funext fun u => (q u).deriv]
  exact (((slow d ε x).add (row₂_d d ε x)).const_mul ((ε:ℂ)^2)).deriv

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.modulation_smooth
#print axioms MigrationGeometry.Carrier.Modulation.jet
