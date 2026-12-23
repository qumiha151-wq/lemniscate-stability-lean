import Migration.Carrier.TimeAlgebra.EnvelopeConvolution

/-! # Absolute Fubini and exact products of continuous weighted time densities -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TimeAlgebra

section
open TimeFourier
variable {k j ℓ : ℕ} {N ξ η x y : ℝ}
variable {U V : ℝ → ℂ} {t : ℝ}

def normalization : ℂ := ((2*π:ℝ):ℂ)⁻¹
def combine (U V : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  normalization * ∫ η, U (ξ-η) * V η

theorem normalization_bound : ‖normalization‖ ≤ 1 := by
  rw [normalization,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have p : |sin (π/2)| ≤ |π/2| := abs_sin_le_abs
  rw [sin_pi_div_two,abs_one,abs_of_pos (by positivity)] at p
  exact inv_le_one_of_one_le₀ (by linarith)

theorem split_kernel (t ξ η : ℝ) : kernel t ξ = kernel t (ξ-η) * kernel t η := by
  rw [kernel,kernel,kernel,←Complex.exp_add]
  push_cast
  ring_nf

theorem product_integrable (c : Continuous U) (d : Continuous V)
    (i : Integrable U) (j : Integrable V) :
    Integrable (Function.uncurry fun ξ η => U (ξ-η) * V η) (volume.prod volume) := by
  have m : Continuous (Function.uncurry fun ξ η => U (ξ-η) * V η) :=
    (c.comp (continuous_fst.sub continuous_snd)).mul (d.comp continuous_snd)
  rw [integrable_prod_iff' m.aestronglyMeasurable]
  refine ⟨Eventually.of_forall (fun η => (i.comp_sub_right η).mul_const (V η)),?_⟩
  have a (η : ℝ) : (∫ ξ, ‖U (ξ-η) * V η‖) = (∫ ξ, ‖U ξ‖) * ‖V η‖ := by
    simp only [norm_mul,integral_mul_const]
    rw [integral_sub_right_eq_self (fun ξ => ‖U ξ‖)]
  simp only [Function.uncurry_apply_pair,a]
  exact j.norm.const_mul _

theorem product_integral (c : Continuous U) (d : Continuous V)
    (i : Integrable U) (j : Integrable V) :
    (∫ ξ, ∫ η, U (ξ-η) * V η) = (∫ ξ, U ξ) * ∫ η, V η := by
  rw [integral_integral_swap (product_integrable c d i j)]
  simp only [integral_mul_const,integral_sub_right_eq_self,integral_const_mul]

end

/-! ## Exact inversion and the logarithmic product bound with angular frequency normalization -/

section
open TimeFourier
variable {k j ℓ : ℕ} {N ξ η x y : ℝ}
variable {U V : ℝ → ℂ} {t : ℝ}
variable {A B : ℝ}

theorem inverse_combine (c : Continuous U) (d : Continuous V)
    (i : Integrable U) (j : Integrable V) (t : ℝ) :
    inverse (combine U V) t = inverse U t * inverse V t := by
  have z : Continuous (kernel (-t)) := by unfold kernel; fun_prop
  have e := product_integral (z.mul c) (z.mul d) (kernel_integrable i (-t))
    (kernel_integrable j (-t))
  have m (ξ : ℝ) : kernel (-t) ξ * combine U V ξ = normalization *
      ∫ η, (kernel (-t) (ξ-η) * U (ξ-η)) * (kernel (-t) η * V η) := by
    rw [combine,mul_left_comm]
    congr 1
    rw [←integral_const_mul]
    congr 1
    funext η
    rw [split_kernel (-t) ξ η]
    ring
  simp only [Pi.mul_apply] at e
  simp only [inverse,m,integral_const_mul,e,normalization]
  ring

theorem combine_bound (n : 2≤N) (l : 1≤k) (h : ℓ≤2) (p : 0≤A) (q : 0≤B)
    (a : ∀ ξ, ‖U ξ‖ ≤ A * envelope k N ξ) (b : ∀ η, ‖V η‖ ≤ B * weight ℓ k N η)
    (ξ : ℝ) :
    ‖combine U V ξ‖ ≤ factor k N * A * B * weight ℓ k N ξ := by
  rw [combine,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) normalization_bound).trans
  obtain ⟨v,w⟩ := convolution n l h ξ
  apply (norm_integral_le_of_norm_le (v.const_mul (A*B))
    (Eventually.of_forall (fun η => ?_))).trans
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left w (by positivity : 0≤A*B)).trans_eq (by ring)
  rw [norm_mul]
  apply (mul_le_mul (a _) (b _) (norm_nonneg _) (mul_nonneg p (envelope_pos _ _ _).le)).trans
  exact le_of_eq (by ring)

end

/-! ## A joint density for products allowing independent exponential time weights -/

section
open TimeFourier
variable {k j ℓ : ℕ} {N ξ η x y : ℝ}
variable {A B α β q : ℝ} {U V : ℝ → ℝ → ℂ} {f g : ℝ → ℝ → ℝ}

/-- Continuity, the frequency weight and exact inversion for a real field on all angles. -/
structure Represents (ℓ k : ℕ) (N α A : ℝ) (f : ℝ → ℝ → ℝ) (U : ℝ → ℝ → ℂ) : Prop where
  cont : Continuous (fun z : ℝ × ℝ => U z.1 z.2)
  bound : ∀ ξ q, ‖U ξ q‖ ≤ A * weight ℓ k N ξ
  exact_at : ∀ t q, inverse (fun ξ => U ξ q) t = ↑(damp α t * f t q)

def product (U V : ℝ → ℝ → ℂ) (ξ q : ℝ) :=
  combine (fun η => U η q) (fun η => V η q) ξ

namespace Represents

theorem nonneg (h : Represents ℓ k N α A f U) : 0≤A :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h.bound 0 0)) (weight_pos _ _ _ _)

theorem section_cont (h : Represents ℓ k N α A f U) (q : ℝ) : Continuous (fun ξ => U ξ q) :=
  h.cont.comp (continuous_id.prodMk continuous_const)

theorem integrable (h : Represents ℓ k N α A f U) (n : 2≤N) (l : 2≤k) (w : ℓ≤2) (q : ℝ) :
    Integrable (fun ξ => U ξ q) :=
  ((weight_integrable n l w).const_mul A).mono' (h.section_cont q).aestronglyMeasurable
    (Eventually.of_forall fun ξ => h.bound ξ q)

theorem product_cont (h : Represents 0 k N α A f U) (d : Represents ℓ k N β B g V)
    (n : 2≤N) (l : 2≤k) (w : ℓ≤2) :
    Continuous (fun z : ℝ × ℝ => product U V z.1 z.2) := by
  apply Continuous.const_mul
  apply continuous_of_dominated (bound:=fun η => A*(B*weight ℓ k N η))
  · intro z
    exact (((h.section_cont z.2).comp (continuous_const.sub continuous_id)).mul
      (d.section_cont z.2)).aestronglyMeasurable
  · intro z
    refine Eventually.of_forall fun η => ?_
    rw [norm_mul]
    exact mul_le_mul ((h.bound _ _).trans
      (mul_le_of_le_one_right h.nonneg (weight_le_one (Nat.zero_le 2) _ _ _)))
      (d.bound _ _) (norm_nonneg _) h.nonneg
  · exact ((weight_integrable n l w).const_mul _).const_mul _
  refine Eventually.of_forall fun η => ?_
  exact (h.cont.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)).mul
    (d.cont.comp (continuous_const.prodMk continuous_snd))

theorem mul (h : Represents 0 k N α A f U) (d : Represents ℓ k N β B g V)
    (n : 2≤N) (l : 2≤k) (w : ℓ≤2) :
    Represents ℓ k N (α+β) (factor k N * A * B) (fun t q => f t q*g t q) (product U V) := by
  refine ⟨h.product_cont d n l w,fun ξ q => ?_,fun t q => ?_⟩
  · apply combine_bound n (by omega) w h.nonneg d.nonneg
    · intro η; simpa only [weight_zero] using h.bound η q
    exact fun η => d.bound η q
  unfold product
  rw [inverse_combine (h.section_cont q) (d.section_cont q)
    (h.integrable n l (Nat.zero_le 2) q) (d.integrable n l w q),h.exact_at,d.exact_at]
  simp only [damp,neg_add,add_mul,exp_add,Complex.ofReal_mul]
  ring

end Represents

end

end TimeAlgebra

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TimeAlgebra.product_integral
#print axioms MigrationGeometry.Carrier.TimeAlgebra.combine_bound
#print axioms MigrationGeometry.Carrier.TimeAlgebra.inverse_combine
#print axioms MigrationGeometry.Carrier.TimeAlgebra.Represents.mul
