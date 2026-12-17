import Migration.Density.Riccati
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! An alternative uniqueness argument for both rescaled limits. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

namespace Turn

variable {Y Z T : ℝ → ℂ} {K : ℂ}

/-- Only continuity is needed at the exceptional point for the
differentiation of the product x Z. -/
theorem product (cont : ContinuousAt Z 0)
    (diff : ∀ x, x ≠ 0 → HasDerivAt Z (T x) x)
    (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t:ℂ)*Z t) (Z x+(x:ℂ)*T x) x := by
  by_cases hx : x=0
  · subst x
    simp only [Complex.ofReal_zero, zero_mul,add_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine (cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have nt : t ≠ 0 := ht
    simp only [Complex.real_smul,zero_add,Complex.ofReal_zero,zero_mul,sub_zero,
      Complex.ofReal_inv]
    rw [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr nt)]
  · simpa using! (hasDerivAt_id' x).ofReal_comp.mul (diff x hx)

theorem first (dy : ∀ x, HasDerivAt Y (Z x) x) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t:ℂ)*Y t + K) (Y x + (x:ℂ)*Z x) x := by
  simpa using! ((hasDerivAt_id' x).ofReal_comp.mul (dy x)).add_const K

theorem second (dy : ∀ x, HasDerivAt Y (Z x) x) (cont : ContinuousAt Z 0)
    (diff : ∀ x, x ≠ 0 → HasDerivAt Z (T x) x) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Y t+(t:ℂ)*Z t) (2*Z x+(x:ℂ)*T x) x := by
  simpa only [two_mul, add_assoc] using! (dy x).add (product cont diff x)

theorem growth {L : ℝ} (b : ∀ x, ‖Y x‖ ≤ L) (x : ℝ) :
    ‖(x:ℂ)*Y x + K‖^2 ≤ (2*(L^2+‖K‖^2)+1)*(1+x^2) := by
  have le : ‖(x:ℂ)*Y x+K‖ ≤ |x| *L+‖K‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (b x) (abs_nonneg x)) _
  refine (pow_le_pow_left₀ (norm_nonneg _) le 2).trans ?_
  have e := sq_nonneg (|x| *L-‖K‖)
  have h : (|x| *L)^2 = x^2*L^2 := by rw [mul_pow,sq_abs]
  rw [sub_sq,h] at e
  rw [add_sq,h]
  nlinarith [sq_nonneg (x*‖K‖),sq_nonneg x,sq_nonneg L]
end Turn

end

section

namespace Turn
variable {Y Z T : ℝ → ℂ} {K σ : ℂ} {E p L : ℝ}

/-- A single real divergence equation rules out both limits of the fast modes.
The second derivative of the original height at zero need not exist. -/
theorem rigidity (freq : σ.im ≠ 0) (he : 0<E) (hp : 0≤p)
    (dy : ∀ x, HasDerivAt Y (Z x) x) (cont : ContinuousAt Z 0)
    (diff : ∀ x, x ≠ 0 → HasDerivAt Z (T x) x)
    (b : ∀ x, ‖Y x‖ ≤ L)
    (eq : ∀ x : ℝ, ((p:ℂ)*x^2+E)*((x:ℂ)*(T x+σ*Y x)+2*Z x+σ*K) =
      2*p*((x:ℂ)^2*Z x-K)) :
    K = 0 ∧ ∀ x, Y x = 0 ∧ Z x = 0 := by
  let M := fun x : ℝ => p*x^2+E
  have pos (x : ℝ) : E≤M x := le_add_of_nonneg_left (by positivity)
  have dm (x : ℝ) : HasDerivAt M (2*p*x) x := by
    convert (((hasDerivAt_id' x).pow 2).const_mul p).add_const E using 1 <;> try rfl
    ring
  have vz := Scalar.zero (F := fun _ => 2*p) freq he
    (show 0<2*(L^2+‖K‖^2)+1 by positivity)
    pos (H:=2*p/E) (fun x => div_le_div_of_nonneg_left (by positivity) he (pos x)) dm
    (first (K:=K) dy) (second dy cont diff)
    (fun x => by
      dsimp [M]
      push_cast
      linear_combination eq x)
    (growth b)
  have hk : K = 0 := by simpa using (vz 0).1
  have hz (x : ℝ) : Y x = 0 := by
    by_cases nx : x = 0
    · subst x
      simpa using (vz 0).2
    · exact (mul_eq_zero.mp (by simpa [hk] using (vz x).1 :
        (x:ℂ)*Y x = 0)).resolve_left (Complex.ofReal_ne_zero.mpr nx)
  refine ⟨hk,fun x => ⟨hz x,?_⟩⟩
  have a := dy x
  rw [show Y=(fun _ => 0) from funext hz] at a
  exact a.unique (hasDerivAt_const _ _)
end Turn

end

section

namespace Turn

variable {Y Z T B : ℝ → ℂ} {σ A P : ℂ} {D L : ℝ}

/-- The finite rescaled width case. The auxiliary constant P is 2A/σ.
No equation at zero involving a second derivative is imposed. -/
theorem finite_width (freq : σ.im ≠ 0) (hd : 0<D) (alpha : σ*P=2*A)
    (dy : ∀ x, HasDerivAt Y (Z x) x) (cont : ContinuousAt Z 0)
    (diff : ∀ x, x ≠ 0 → HasDerivAt Z (T x) x)
    (b : ∀ x, ‖Y x‖ ≤ L)
    (center : B 0 = A)
    (flux : ∀ x : ℝ, ((x:ℂ)^2+(D:ℂ)^2)*B x = -(D:ℂ)*Z x-P)
    (eq : ∀ x : ℝ, x ≠ 0 → (x:ℂ)*(T x+σ*Y x) = 2*D*(B x-A)) :
    A = 0 ∧ ∀ x, Y x = 0 ∧ Z x = 0 ∧ B x = 0 := by
  have extn (x : ℝ) : (x:ℂ)*(T x+σ*Y x) = 2*D*(B x-A) := by
    by_cases hx : x=0
    · simp [hx,center]
    · exact eq x hx
  have r := rigidity (K:=(D:ℂ)*P) freq (sq_pos_of_pos hd) zero_le_one dy cont diff b
    (fun x => by
      rw [extn]
      push_cast
      linear_combination 2*(D:ℂ)*flux x +
        (D:ℂ)*((x:ℂ)^2+(D:ℂ)^2)*alpha)
  have hp := (mul_eq_zero.mp r.1).resolve_left (Complex.ofReal_ne_zero.mpr hd.ne')
  rw [hp,mul_zero] at alpha
  refine ⟨(mul_eq_zero.mp alpha.symm).resolve_left (by norm_num),fun x => ⟨(r.2 x).1,(r.2 x).2,?_⟩⟩
  have hp' : (x:ℂ)^2+(D:ℂ)^2 ≠ 0 := by
    exact_mod_cast (show x^2+D^2 ≠ 0 by positivity)
  have hf := flux x
  rw [(r.2 x).2,hp,mul_zero,sub_zero] at hf
  exact (mul_eq_zero.mp hf).resolve_left hp'

/-- The width tends to infinity in the new units. -/
theorem infinite_width (freq : σ.im ≠ 0) (alpha : σ*P=2*A)
    (dy : ∀ x, HasDerivAt Y (Z x) x) (cont : ContinuousAt Z 0)
    (diff : ∀ x, x ≠ 0 → HasDerivAt Z (T x) x)
    (b : ∀ x, ‖Y x‖ ≤ L)
    (center : -Z 0 = A)
    (eq : ∀ x : ℝ, x ≠ 0 → (x:ℂ)*(T x+σ*Y x) = 2*(-Z x-A)) :
    A = 0 ∧ ∀ x, Y x = 0 ∧ Z x = 0 := by
  have extn (x : ℝ) : (x:ℂ)*(T x+σ*Y x) = 2*(-Z x-A) := by
    by_cases hx : x=0
    · simp [hx,center]
    · exact eq x hx
  have r := rigidity (K:=P) freq zero_lt_one le_rfl dy cont diff b
    (fun x => by
      rw [extn,alpha]
      push_cast
      ring)
  rw [r.1,mul_zero] at alpha
  exact ⟨(mul_eq_zero.mp alpha.symm).resolve_left (by norm_num),r.2⟩
end Turn

end

end MigrationGeometry.Density
