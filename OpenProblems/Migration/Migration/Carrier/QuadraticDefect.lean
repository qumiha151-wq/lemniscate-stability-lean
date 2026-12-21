import Migration.Carrier.CorrectedMotion

/-! # The auxiliary equation cancels the first error at each point of the moving curve -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y Z A B : ℝ → ℝ → ℂ} {ε x t τ : ℝ}

def scheme (ε : ℝ) (Z A B : ℝ → ℂ) (x a : ℝ) (Zt At : ℂ) : Scale :=
  data ε Z A B x a (((3*stress:ℝ):ℂ) * phaseRate (Z a) (A a)) (timeTail ε x Zt At)

def error (ε : ℝ) (Z A B : ℝ → ℂ) (x a : ℝ) (Zt At : ℂ) :=
  (scheme ε Z A B x a Zt At).coefficient ε x

def normalDefect (X : ℝ → ℝ → ℂ) (τ x : ℝ) :=
  defect (X τ) x (deriv (fun s => X s x) τ)

theorem quadratic (d : ε ≠ 0) (l : slowTime ε τ = t)
    (f : ∀ y, HasDerivAt (Y t) (Z t y) y)
    (g : ∀ y, HasDerivAt (Z t) (A t y) y)
    (b : ∀ y, HasDerivAt (A t) (B t y) y)
    (c : ContDiff ℝ ∞ (Z t)) (o : ContDiff ℝ ∞ (B t))
    {Zt At : ℂ} (y : HasDerivAt (fun s => Y s (ε*x)) (phaseRate (Z t (ε*x)) (A t (ε*x))) t)
    (z : HasDerivAt (fun s => Z s (ε*x)) Zt t)
    (a : HasDerivAt (fun s => A s (ε*x)) At t)
    (u : Z t (ε*x) ≠ 0) (v : modulation ε (Z t) (B t) x ≠ 0) :
    normalDefect (motion ε Y Z A) τ x / ‖Z t (ε*x)‖ =
      ε^2 * error ε (Z t) (A t) (B t) x (ε*x) Zt At := by
  have w : deriv (motion ε Y Z A τ) = modulation ε (Z t) (B t) * T := by
    funext s
    rw [show motion ε Y Z A τ = placed ε (Y t) (Z t) (A t) from by rw [← l]; rfl]
    exact (placed_d d f g b s).deriv
  have m : (scheme ε (Z t) (A t) (B t) x (ε*x) Zt At).Matches ε
      (modulation ε (Z t) (B t)) x := jet ε x g b o _ _
  rw [normalDefect,(motion_rate d l y z a).deriv]
  exact m.balanced w (modulation_smooth _ c o) u v rfl

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.quadratic
