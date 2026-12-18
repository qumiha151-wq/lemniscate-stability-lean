import SolitonClassification.Endpoint.Model

/-! # The derivatives in arclength -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Endpoint

variable {s u : ℝ} {t : ℝ → ℝ}

theorem E_der (a ω₀ : ℝ) (dt : HasDerivAt t u s) :
    HasDerivAt (fun r => E a ω₀ (t r)) (u*t s*J₁ a ω₀ (t s)) s := by
  apply (((dt.pow 2).const_mul (R a^2/2)).add
    ((((dt.pow 5).const_mul p).sub ((dt.pow 6).const_mul (q a))).const_mul
      (a*ω₀^2/D a))).congr_deriv
  unfold J₁
  ring

theorem J₁_der (a ω₀ : ℝ) (dt : HasDerivAt t u s) :
    HasDerivAt (fun r => J₁ a ω₀ (t r)) (u*t s*I₁ a ω₀ (t s)) s := by
  apply (((((dt.pow 3).const_mul (5*p)).sub ((dt.pow 4).const_mul (6*q a))).const_mul
    (a*ω₀^2/D a)).const_add (R a^2)).congr_deriv
  unfold I₁
  ring

theorem F_der (a : ℝ) (dt : HasDerivAt t u s) :
    HasDerivAt (fun r => F a (t r)) (u*t s*J₂ a (t s)/(d a*R a)) s := by
  have z := (dt.const_mul (j a)).sub ((dt.pow 4).const_mul (n*X a))
  apply ((dt.mul (((dt.pow 2).const_mul (B a)).add
    (z.const_mul a))).div_const (d a*R a)).congr_deriv
  simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply,J₂]
  ring

theorem J₂_der (a : ℝ) (dt : HasDerivAt t u s) :
    HasDerivAt (fun r => J₂ a (t r)) (u*I₂ a (t s)) s := by
  apply (((dt.const_mul (3*B a)).add_const (2*a*j a)).sub
    ((dt.pow 3).const_mul (5*a*n*X a))).congr_deriv
  unfold I₂
  ring

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

def hgt (x : ℝ) := √(sin x)

theorem hgt_sq {x : ℝ} (h : x ∈ Icc (0:ℝ) π) : hgt x^2=sin x :=
  Real.sq_sqrt (sin_nonneg_of_mem_Icc h)

theorem hgt_cos {x : ℝ} (h : x ∈ Icc (0:ℝ) π) : cos x^2=1-hgt x^4 := by
  rw [show hgt x^4=(hgt x^2)^2 by ring,hgt_sq h]
  linarith [sin_sq_add_cos_sq x]

theorem hgt_pos {x : ℝ} (h : x ∈ Ioo (0:ℝ) π) : 0 < hgt x :=
  sqrt_pos.mpr (sin_pos_of_pos_of_lt_pi h.1 h.2)

theorem Band.atHgt {a ω₀ x : ℝ} (b : Band a ω₀) (h : x ∈ Icc (0:ℝ) π) :
    Box a (hgt x) := by
  apply b.rect (sqrt_nonneg _)
  change hgt x ≤ 1
  nlinarith [hgt_sq h,sin_le_one x]

theorem hgt_der {s u : ℝ} {x : ℝ → ℝ}
    (h : x s ∈ Ioo (0:ℝ) π) (dx : HasDerivAt x u s) :
    HasDerivAt (fun r => hgt (x r)) (u*cos (x s)/(2*hgt (x s))) s := by
  apply (dx.sin.sqrt (sin_pos_of_pos_of_lt_pi h.1 h.2).ne').congr_deriv
  unfold hgt
  ring

theorem cos_der {s u : ℝ} {x : ℝ → ℝ}
    (h : x s ∈ Icc (0:ℝ) π) (dx : HasDerivAt x u s) :
    HasDerivAt (fun r => cos (x r)) (-u*hgt (x s)^2) s := by
  apply dx.cos.congr_deriv
  rw [hgt_sq h]
  ring

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Band
variable {a ω₀ t : ℝ} (b : Band a ω₀)
include b

variable {s k : ℝ} {x : ℝ → ℝ} (h : x s ∈ Ioo (0:ℝ) π) (dx : HasDerivAt x (k/ω₀) s)
include h dx

theorem derE :
    HasDerivAt (fun r => E a ω₀ (hgt (x r))) (k*V a ω₀ (hgt (x s)) (cos (x s))) s := by
  apply (E_der a ω₀ (hgt_der h dx)).congr_deriv
  have u := hgt_pos h
  have v := b.pos
  unfold V
  field_simp

theorem derF :
    HasDerivAt (fun r => F a (hgt (x r))) (k*G a ω₀ (hgt (x s)) (cos (x s))) s := by
  apply (F_der a (hgt_der h dx)).congr_deriv
  have u := hgt_pos h
  have v := b.pos
  have i := b.dp
  have w := b.rp
  unfold G
  field_simp

end Band

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Band
variable {a ω₀ t : ℝ} (b : Band a ω₀)
include b

variable {s k : ℝ} {x : ℝ → ℝ} (h : x s ∈ Ioo (0:ℝ) π) (dx : HasDerivAt x (k/ω₀) s)
include h dx

theorem derV :
    HasDerivAt (fun r => V a ω₀ (hgt (x r)) (cos (x r)))
      (k*(source a (hgt (x s))-E a ω₀ (hgt (x s)))) s := by
  have hx := Ioo_subset_Icc_self h
  apply (((J₁_der a ω₀ (hgt_der h dx)).mul (cos_der hx dx)).div_const (2*ω₀)).congr_deriv
  have u := hgt_pos h
  have v := b.pos
  rw [←b.sourceV,←hgt_cos hx]
  field_simp
  ring

theorem derG :
    HasDerivAt (fun r => G a ω₀ (hgt (x r)) (cos (x r)))
      (k/K a (hgt (x s))*(1+r₂ a (hgt (x s)))-k*F a (hgt (x s))) s := by
  have hx := Ioo_subset_Icc_self h
  apply (((J₂_der a (hgt_der h dx)).mul (cos_der hx dx)).div_const (2*ω₀*d a*R a)).congr_deriv
  have u := hgt_pos h
  have v := b.pos
  have i := b.dp
  have w := b.rp
  have l := b.Kp (b.atHgt hx) u
  have e := b.sourceG (b.atHgt hx)
  rw [←hgt_cos hx] at e
  field_simp
  linear_combination k*e

end Band

end ClosedSimilarity.Endpoint

#print axioms ClosedSimilarity.Endpoint.E_der
#print axioms ClosedSimilarity.Endpoint.J₁_der
#print axioms ClosedSimilarity.Endpoint.F_der
#print axioms ClosedSimilarity.Endpoint.J₂_der
#print axioms ClosedSimilarity.Endpoint.hgt_der
#print axioms ClosedSimilarity.Endpoint.hgt_cos
#print axioms ClosedSimilarity.Endpoint.Band.derE
#print axioms ClosedSimilarity.Endpoint.Band.derF
#print axioms ClosedSimilarity.Endpoint.Band.derV
#print axioms ClosedSimilarity.Endpoint.Band.derG
