import SolitonClassification.Mirror.ReadPeriod

/-! # Comparing two positive shifts using an increasing lift and a second angle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

def Advances (f : ℝ → ℝ) (a x : ℝ) := ∀ s, f (s+a)=f s+x

theorem compare_increments {f g : ℝ → ℝ} (h : StrictMono f)
    {a b x y : ℝ} {m n : ℕ} (u : Advances f a (m*cycle)) (v : Advances f b (n*cycle))
    (r : Advances g a x) (s : Advances g b y) :
    (n:ℝ)*a=m*b ∧ (n:ℝ)*x=m*y := by
  have k : (n:ℝ)*a=m*b := by
    apply h.injective
    rw [←zero_add ((n:ℝ)*a),←zero_add ((m:ℝ)*b),repeat_angle u n,repeat_angle v m]
    ring
  refine ⟨k,add_left_cancel (a:=g 0) ?_⟩
  rw [←repeat_angle r n,←repeat_angle s m,k]

theorem coprime_ratio {σ a b : ℝ} {N M r : ℕ} {z : ℤ} (h : Sign σ)
    (d : 0<M) (j : 0<r) (c : Nat.Coprime N M)
    (k : (r:ℝ)*a=M*b)
    (e : (r:ℝ)*(σ*N*(2*π))=M*((z:ℝ)*(2*π))) :
    ∃ l : ℕ, 0<l ∧ r=M*l ∧ b=l*a := by
  have w : (r:ℝ)*(σ*N)=M*z := by
    apply mul_right_cancel₀ (show 2*π≠0 by positivity)
    linear_combination e
  have v : M∣r := by
    apply Int.natCast_dvd_natCast.mp
    apply c.symm.isCoprime.dvd_of_dvd_mul_right
    rcases h with rfl|rfl
    · refine ⟨z,?_⟩
      rw [one_mul] at w
      exact_mod_cast w
    refine ⟨-z,?_⟩
    have u : (r:ℝ)*N=M*(-(z:ℝ)) := by linear_combination -w
    exact_mod_cast u
  obtain ⟨l,rfl⟩ := v
  refine ⟨l,Nat.pos_of_ne_zero (fun y => by simp [y] at j),rfl,?_⟩
  rw [Nat.cast_mul,mul_assoc] at k
  exact (mul_left_cancel₀ (by exact_mod_cast d.ne' : (M:ℝ)≠0) k).symm

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.compare_increments
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.coprime_ratio
