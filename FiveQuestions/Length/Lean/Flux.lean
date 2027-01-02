module

public import Passage
import all Passage

/-! The radial density and its local flux along rescaled free elastic flow. -/
public noncomputable section
open Set MeasureTheory
namespace FiveQuestions.Flux

def weight (R : ℝ) : ℝ := 83/50 + R/25 + 27/(50*(R+2))
def offset (R : ℝ) : ℝ := 123/50 + 9*R/100 - 729/(100*(R+2))
def density (R u : ℝ) := weight R*u^2 + offset R

def diss (a b a₁ b₁ a₂ R u p h g f : ℝ) :=
  a*f^2 + (8*a₁*h*p + 6*a₁*u^2*g + 4*a₁*u + 8*a₂*h^2*u - b*u + 2*b₁*g)*f +
  (2*R*a₁-a)*u^2 + b + 2*R*b₁

def transport (a a₁ u p h f w : ℝ) := a*(-2*u*w+2*p*f)+4*a₁*h*u*f

def change (a b a₁ b₁ R u g f w : ℝ) :=
  (a₁*u^2+b₁)*(-2*(R+g*f)) + 2*a*u*(-w-u*(u*f-1)) + (a*u^2+b)*(u*f-1)

theorem change_density {a b u J : ℝ → ℝ} {t a₁ b₁ R g f w : ℝ}
    (ha : HasDerivAt a (a₁*(-2*(R+g*f))) t)
    (hb : HasDerivAt b (b₁*(-2*(R+g*f))) t)
    (hu : HasDerivAt u (-w-u t*(u t*f-1)) t)
    (hj : HasDerivAt J (u t*f-1) t) (hc : J t = 1) :
    HasDerivAt (fun x => (a x * u x^2+b x)*J x)
      (change (a t) (b t) a₁ b₁ R (u t) g f w) t := by
  convert ((ha.mul (hu.pow 2)).add hb).mul hj using 1 <;> first | rfl | (rw [hc]; unfold change; simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply]; ring)

theorem balance {a a₁ u p h f w : ℝ → ℝ} {x b b₁ a₂ R g W : ℝ}
    (ha : HasDerivAt a (2*h x*a₁ x) x) (ha₁ : HasDerivAt a₁ (2*h x*a₂) x)
    (hu : HasDerivAt u (p x) x) (hp : HasDerivAt p ((f x-u x^3)/2) x)
    (hh : HasDerivAt h (1+u x*g) x) (hf : HasDerivAt f (w x) x)
    (hw : HasDerivAt w W x) :
    HasDerivAt (fun y => transport (a y) (a₁ y) (u y) (p y) (h y) (f y) (w y))
      (change (a x) b (a₁ x) b₁ R (u x) g (f x) W +
        diss (a x) b (a₁ x) b₁ a₂ R (u x) (p x) (h x) g (f x)) x := by
  have he := (ha.mul (((hu.const_mul (-2)).mul hw).add
    ((hp.const_mul 2).mul hf))).add ((((ha₁.const_mul 4).mul hh).mul hu).mul hf)
  unfold transport change diss
  convert he using 1 <;> first | rfl | (simp only [Pi.mul_apply, Pi.add_apply]; ring)

theorem reverse (a b a₁ b₁ a₂ R u p h g f : ℝ) :
    diss a b a₁ b₁ a₂ R u (-p) (-h) g f = diss a b a₁ b₁ a₂ R u p h g f := by
  unfold diss
  ring

theorem reflect (a b a₁ b₁ a₂ R u p h g f : ℝ) :
    diss a b a₁ b₁ a₂ R (-u) (-p) h (-g) (-f) = diss a b a₁ b₁ a₂ R u p h g f := by
  unfold diss
  ring

theorem circle (k : ℝ) :
    diss (47/25) (3/25) (-1/50) (9/10) (1/25) 1 1 0 0 (-1) k =
      47/25*(k-1)^2 + 47/25*(k-1) := by
  unfold diss
  ring

theorem weight_lower {R : ℝ} (hr : 0 ≤ R) :
    83/50+R/25 ≤ weight R := by
  unfold weight
  exact le_add_of_nonneg_right (by positivity)

theorem background {R : ℝ} (hr : 0 ≤ R) :
    1/4 + 3*R/100 ≤ offset R + 3/(R+2) - 6*R/(R+2)^2 := by
  have he : 0 < R+2 := by positivity
  unfold offset
  field_simp
  linarith only [sq_nonneg (R-121/490),pow_nonneg hr 3]

theorem coercive (h g u : ℝ) {R : ℝ} (hr : R=h^2+g^2) :
    1/4 + 3*R/100 + (83/100 + R/50)*u^2 ≤
      density R u + 3*(1+u*g)/(R+2) - 6*h^2/(R+2)^2 := by
  have hh : 0 ≤ R := by rw [hr]; positivity
  have he : 0 < R+2 := by positivity
  have h₁ : 0 ≤ 3/4*u^2 + 3*u*g/(R+2) + 3*g^2/(R+2)^2 := by
    field_simp
    linarith only [sq_nonneg (u*(R+2) + 2*g)]
  have h₂ : 3/4*u^2 + 3*g^2/(R+2)^2 ≤
      (83/100+R/50)*u^2 + 6*(R-h^2)/(R+2)^2 := by
    rw [show R-h^2=g^2 by linarith only [hr]]
    apply add_le_add
    · linarith only [sq_nonneg u,mul_nonneg hh (sq_nonneg u)]
    · exact div_le_div_of_nonneg_right (by linarith only [sq_nonneg g]) (sq_nonneg _)
  unfold density
  have hw := mul_le_mul_of_nonneg_right (weight_lower hh) (sq_nonneg u)
  simp only [div_eq_mul_inv] at h₁ h₂ hw ⊢
  have hb := background hh
  simp only [div_eq_mul_inv] at hb
  linarith only [h₁,h₂,hw,hb]

theorem center_value : density 1 1 = 2 := by
  unfold density offset weight
  norm_num

theorem discriminant {a b c : ℝ} (ha : 0 < a) (hd : b^2 ≤ 4*a*c) (f : ℝ) :
    0 ≤ a*f^2+b*f+c := by
  apply le_of_mul_le_mul_left _ (show 0 < 4*a by positivity)
  linarith only [sq_nonneg (2*a*f+b),hd]

theorem compact_speed (u p f w s : ℝ) (hw : w = 2*p*s^2) :
    ((4*u^3*p + 8*p*((f-u^3)/2))*s^4)/4 = w*(f*s^2)/2 := by
  rw [hw]
  ring

theorem angular_balance (J D α s : ℝ) (hint : J = -D + 4*s*α) :
    -s*α = -(J+D)/4 := by
  linarith only [hint]

#print axioms change_density
#print axioms balance
#print axioms reverse
#print axioms reflect
#print axioms circle
#print axioms weight_lower
#print axioms background
#print axioms coercive
#print axioms center_value
#print axioms discriminant
#print axioms compact_speed
#print axioms angular_balance
end FiveQuestions.Flux
