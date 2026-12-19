import SolitonClassification.Limits.DriftFrame

/-! # Testing a multiplier on all normalized monomials of bounded degree -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

namespace Frame
variable (d : Frame)

def Dom (T : Reading) (N : ℕ) (D : ℝ) : Prop :=
  ∀ i j k : ℕ, i≤1 → i+j+k≤N → ∀ f : Wave, |T (d.atom i j k f)|≤D*‖f‖

def Cost (F : Test) (l : ℕ) (B : ℝ) : Prop :=
  ∀ (T : Reading) (N : ℕ) (D : ℝ), 0≤D → d.Dom T (N+l) D →
    ∀ i j k : ℕ, i≤1 → i+j+k≤N → ∀ f : Wave, |T (F*d.atom i j k f)|≤B*D*‖f‖

def multiply (T : Reading) (F : Test) : Reading :=
  T.comp (LinearMap.mul ℝ Test F)

namespace Cost
variable {d} {T : Reading} {l k N : ℕ} {F G : Test} {A B D : ℝ}

theorem mono (a : d.Cost F l A) (h : l≤k) (b : A≤B) : d.Cost F k B := by
  intro T n r p j i u v q w f
  exact (a T n r p (fun _ _ _ e s => j _ _ _ e (s.trans (Nat.add_le_add_left h _)))
    i u v q w f).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b p) (norm_nonneg _))

theorem mul (a : d.Cost F l A) (b : d.Cost G k B) (i : 0≤A) :
    d.Cost (F*G) (l+k) (B*A) := by
  intro T n r p j u v w q s f
  have h : d.Dom (multiply T F) (n+k) (A*r) := a T (n+k) r p
    (by rwa [add_assoc,add_comm k l])
  rw [mul_assoc,mul_assoc B]
  exact b (multiply T F) n (A*r) (mul_nonneg i p) h u v w q s f

theorem add (a : d.Cost F l A) (b : d.Cost G l B) :
    d.Cost (F+G) l (A+B) := by
  intro T n r p j i u v q w f
  rw [add_mul,map_add,add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (a T n r p j i u v q w f)
    (b T n r p j i u v q w f))

end Cost

end Frame

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Frame.Cost.mul
#print axioms ClosedSimilarity.Limits.Exponential.Frame.Cost.add
