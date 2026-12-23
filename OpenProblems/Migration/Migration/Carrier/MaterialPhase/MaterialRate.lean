import Migration.Carrier.MaterialPhase.AngularStress

/-! # The phase rate for normalized material labels via the reciprocal tangent -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MaterialPhase

section
open Correction SlowHeat
variable {X : Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open Modulation Chart
variable {p R : ℝ}

namespace Material
variable {Q : ℝ → ℝ}

/-- At a fixed time the material label has derivative p m and the scale is R. -/
def curve (X : Fields) (R t : ℝ) (Q : ℝ → ℝ) (a : ℝ) := (R:ℂ)*pos X t (Q a)
def T (X : Fields) (p R t q : ℝ) := (R:ℂ)/((p:ℂ)*↑(X.m t q)) * tangent X t q
def W (X : Fields) (p R t q : ℝ) := (p:ℂ)/(R:ℂ) * Chart.stress X t q

def InverseSlope (X : Fields) (p t : ℝ) (Q : ℝ → ℝ) :=
  ∀ a, HasDerivAt Q (p * X.m t (Q a))⁻¹ a

theorem spatial (h : Sound X) (b : t≤0) (u : InverseSlope X p t Q) (a : ℝ) :
    HasDerivAt (curve X R t Q) (T X p R t (Q a)) a := by
  apply (((h.pos_q b (Q a)).scomp a (u a)).const_mul (R:ℂ)).congr_deriv
  rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,T,div_eq_mul_inv,mul_assoc]

theorem stress_deriv (h : Sound X) (b : t≤0) (y : 0<p) (u : InverseSlope X p t Q) (a : ℝ) :
    HasDerivAt (W X p R t ∘ Q) ((1:ℂ)/((R:ℂ)*↑(X.m t (Q a))) * stressQ X t (Q a)) a := by
  have e := ((h.stress_q b (Q a)).scomp a (u a)).const_mul ((p:ℂ)/(R:ℂ))
  apply e.congr_deriv
  rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul]
  have v : (p:ℂ) ≠ 0 := by exact_mod_cast y.ne'
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

end Material

end

/-! ## The normalized material reciprocal tangent is exactly the angular stress -/

section
open Correction SlowHeat
variable {X : Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open Modulation Chart
variable {p R : ℝ}

namespace Material
variable {Q : ℝ → ℝ}

theorem nonzero (h : Sound X) (b : t≤0) (y : 0<p) (r : 0<R) (q : ℝ) :
    T X p R t q ≠ 0 := by
  have i := h.m_pos b q
  exact mul_ne_zero (div_ne_zero (by exact_mod_cast r.ne')
    (mul_ne_zero (by exact_mod_cast y.ne') (by exact_mod_cast i.ne'))) (h.tangent_ne b _)

theorem pairing (X : Fields) (t q : ℝ) :
    (X.D t q:ℂ) * (conj (tangent X t q) * tangent X t q) = ↑(X.m t q) := by
  rw [Complex.conj_mul',m_eq,Complex.ofReal_mul,Complex.ofReal_pow]

theorem reciprocal (h : Sound X) (b : t≤0) (y : 0<p) (r : 0<R) (q : ℝ) :
    dual (T X p R t q) = W X p R t q := by
  have m : (X.m t q:ℂ) ≠ 0 := by exact_mod_cast (h.m_pos b q).ne'
  have k : (p:ℂ) ≠ 0 := by exact_mod_cast y.ne'
  have g : (R:ℂ) ≠ 0 := by exact_mod_cast r.ne'
  have f : conj (T X p R t q) ≠ 0 := by simpa using nonzero h b y r q
  rw [dual,←one_div,div_eq_iff f]
  symm
  simp only [T,W,Chart.stress,map_mul,map_div₀,Complex.conj_ofReal]
  field_simp
  linear_combination pairing X t q

theorem square (X : Fields) (p R t q : ℝ) :
    conj (W X p R t q) * W X p R t q =
      ((p:ℂ)/(R:ℂ))^2 * (X.D t q:ℂ) * (X.m t q:ℂ) := by
  simp only [W,Chart.stress,map_mul,map_div₀,Complex.conj_ofReal]
  linear_combination ((p:ℂ)/(R:ℂ))^2 * (X.D t q:ℂ) * pairing X t q

end Material

end

/-! ## The physical time factor after normalization to a two-pi material period -/

section
open Correction SlowHeat
variable {X : Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open Modulation Chart
variable {p R : ℝ}

namespace Material
variable {Q : ℝ → ℝ}

def chartRate (X : Fields) (t q : ℝ) :=
  velocity X t q + (dilation X t:ℂ)*pos X t q - (β X t q:ℂ)*tangent X t q

theorem tangent_rate (h : Sound X) (b : t≤0) (y : 0<p) (r : 0<R)
    (u : InverseSlope X p t Q) (a : ℝ) :
    phaseRate (deriv (curve X R t Q) a) (deriv (deriv (curve X R t Q)) a) =
      (p:ℂ)^2/(R:ℂ)^3 * chartRate X t (Q a) := by
  have e : dual ∘ deriv (curve X R t Q) = W X p R t ∘ Q := by
    funext x
    simp only [Function.comp_apply,(spatial (R:=R) h b u x).deriv,reciprocal h b y r]
  have z : deriv (curve X R t Q) a ≠ 0 :=
    ((spatial h b u a).deriv).symm ▸ nonzero h b y r (Q a)
  have j := stress_deriv (R:=R) h b y u a
  rw [←e] at j
  rw [stress_rate z j,(spatial h b u a).deriv,reciprocal h b y r,square,
    chartRate,h.vector_law b]
  have k : (X.m t (Q a):ℂ) ≠ 0 := by exact_mod_cast (h.m_pos b _).ne'
  have g : (R:ℂ) ≠ 0 := by exact_mod_cast r.ne'
  field_simp

theorem normalized_clock (h : Sound X) (b : t≤0) (y : 0<p) (r : 0<R)
    (u : InverseSlope X p t Q) (a : ℝ) :
    (R^4/p^2) • phaseRate (deriv (curve X R t Q) a) (deriv (deriv (curve X R t Q)) a) =
      (R:ℂ) * chartRate X t (Q a) := by
  rw [tangent_rate h b y r u,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_pow]
  have g : (R:ℂ) ≠ 0 := by exact_mod_cast r.ne'
  have k : (p:ℂ) ≠ 0 := by exact_mod_cast y.ne'
  field_simp

end Material

end

end MaterialPhase

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MaterialPhase.Material.spatial
#print axioms MigrationGeometry.Carrier.MaterialPhase.Material.stress_deriv
#print axioms MigrationGeometry.Carrier.MaterialPhase.Material.reciprocal
#print axioms MigrationGeometry.Carrier.MaterialPhase.Material.square
#print axioms MigrationGeometry.Carrier.MaterialPhase.Material.tangent_rate
#print axioms MigrationGeometry.Carrier.MaterialPhase.Material.normalized_clock
