import Migration.Carrier.TimeSynthesis.HighOutputs

/-! # Exact time differentiation and the mass correction by an input-output frequency identity -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TimeSynthesis

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {i j k J : ℕ} {A B C H R S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}
open TimeAlgebra
variable {X : ℝ → ℝ} {F : ℝ → ℝ → ℂ} {ℓ : ℕ}
variable {Y : ℝ → ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ} {q : ℝ}

theorem wave_deriv (ξ t : ℝ) (z : ℂ) :
    HasDerivAt (fun s => kernel (-s) ξ*z) (kernel (-t) ξ * ((ξ:ℂ)*Complex.I*z)) t := by
  have b := (((((hasDerivAt_id' t).const_mul ξ).ofReal_comp).mul_const
    Complex.I).cexp).mul_const z
  simpa only [kernel,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_one,neg_mul_neg,
    mul_one,mul_assoc] using b

theorem inverse_deriv (a : Integrable U) (b : Integrable (fun ξ : ℝ => (ξ:ℂ)*Complex.I*U ξ))
    (t : ℝ) :
    HasDerivAt (inverse U) (inverse (fun ξ : ℝ => (ξ:ℂ)*Complex.I*U ξ) t) t := by
  have z := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun s ξ => kernel (-s) ξ*U ξ)
    (F':=fun s ξ => kernel (-s) ξ*((ξ:ℂ)*Complex.I*U ξ))
    (x₀:=t) (s:=univ) univ_mem
    (Eventually.of_forall fun s => (kernel_integrable a (-s)).aestronglyMeasurable)
    (kernel_integrable a (-t)) (kernel_integrable b (-t)).aestronglyMeasurable
    (Eventually.of_forall fun ξ s _ => by rw [norm_mul,kernel_norm,one_mul])
    b.norm (Eventually.of_forall fun ξ s _ => wave_deriv ξ s _)
  exact z.2.const_mul _

theorem inverse_sub (a : Integrable U) (b : Integrable f) (t : ℝ) :
    inverse (fun ξ => U ξ-f ξ) t = inverse U t - inverse f t := by
  simp only [inverse,mul_sub,integral_sub (kernel_integrable a _) (kernel_integrable b _)]

theorem inverse_add (a : Integrable U) (b : Integrable f) (t : ℝ) :
    inverse (fun ξ => U ξ+f ξ) t = inverse U t + inverse f t := by
  simp only [inverse,mul_add,integral_add (kernel_integrable a _) (kernel_integrable b _)]

theorem inverse_scale (U : ℝ → ℂ) (z : ℂ) (t : ℝ) :
    inverse (fun ξ => z*U ξ) t = z * inverse U t := by
  simp only [inverse,mul_left_comm (kernel _ _) z,integral_const_mul]
  ring

theorem shifted_deriv (a : Integrable U) (b : Integrable (fun ξ => frequency ξ*U ξ))
    (t : ℝ) :
    HasDerivAt (inverse U) (inverse (fun ξ => frequency ξ*U ξ) t - 1/2*inverse U t) t := by
  have z : (fun ξ : ℝ => (ξ:ℂ)*Complex.I*U ξ) =
      (fun ξ => frequency ξ*U ξ - 1/2*U ξ) := by
    funext ξ
    rw [frequency,add_mul,add_sub_cancel_right]
  have y : Integrable (fun ξ : ℝ => (ξ:ℂ)*Complex.I*U ξ) := by
    rw [z]
    exact b.sub (a.const_mul (1/2:ℂ))
  have u := inverse_deriv a y t
  rw [z,inverse_sub b (a.const_mul (1/2:ℂ)),inverse_scale] at u
  exact u

end

/-! ## Exact commutation of the shifted derivative with a moving symbol -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {i j k J : ℕ} {A B C H R S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}
open TimeAlgebra
variable {X : ℝ → ℝ} {F : ℝ → ℝ → ℂ} {ℓ : ℕ}
variable {Y : ℝ → ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ} {q : ℝ}

def incoming (G : ℝ → ℝ → ℝ → ℂ) (η q δ : ℝ) := frequency η*G η q δ

theorem shifts_scale (z : ℂ) :
    shifts d l (fun x => z*f x) = fun ζ => z*shifts d l f ζ := by
  funext ζ
  simp only [shifts,formula,←mul_sub,mul_left_comm (kernel _ _) z,integral_const_mul]

theorem packets_incoming (d : ℝ → ℝ) (l : ℝ) (G : ℝ → ℝ → ℝ → ℂ) (q η ζ : ℝ) :
    packets d l (incoming G) q η ζ = frequency η*packets d l G q η ζ := by
  exact congrFun (shifts_scale (d:=d) (l:=l) (f:=G η q) (frequency η)) ζ

theorem frequency_shift (ξ η : ℝ) :
    ((ξ-η:ℝ):ℂ)*Complex.I = frequency ξ - frequency η := by
  rw [frequency,frequency,Complex.ofReal_sub]
  ring

theorem exact_shift (a : Integrable (fun η => packets d l G q η (ξ-η)))
    (b : Integrable (fun η => packets d l (incoming G) q η (ξ-η))) :
    correction 1 d l G ξ q =
      frequency ξ*spectrum d l G ξ q - spectrum d l (incoming G) ξ q := by
  have m : (fun η => differential 1 (packets d l G q) η (ξ-η)) =
      fun η => frequency ξ*packets d l G q η (ξ-η)-packets d l (incoming G) q η (ξ-η) := by
    funext η
    rw [differential,pow_one,frequency_shift,sub_mul,packets_incoming]
  have z (F : ℝ → ℝ → ℝ → ℂ) :
      spectrum d l F ξ q = F ξ q l+mix (packets d l F q) ξ := rfl
  rw [z,z,correction,mix,m,integral_sub (a.const_mul _) b,integral_const_mul]
  simp only [mix,incoming]
  ring

theorem frequency_upper (ξ : ℝ) : ‖frequency ξ‖ ≤ 1+|ξ| := by
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  norm_num
  linarith

theorem Slices.widen (h : Slices N A S X G) (e : ∀ ξ, X ξ≤Y ξ) : Slices N A S Y G :=
  ⟨h.cont,fun η q => enlargement (h.bound η q) (mul_le_mul_of_nonneg_left (e η) h.size),
    h.size,h.scale⟩

theorem Slices.weighted_input (h : Slices N A S (envelope k N) G) :
    Slices N A S (weight 2 k N) (incoming G) := by
  refine ⟨?_,?_,h.size,h.scale⟩
  · intro δ r
    exact (frequency_cont.comp continuous_fst).mul (h.cont δ r)
  intro η q δ r
  apply ((h.bound η q δ r).scale (frequency η)).mono _ le_rfl
  apply (mul_le_mul_of_nonneg_right (frequency_upper η)
    (mul_nonneg h.size (envelope_pos _ _ _).le)).trans_eq
  rw [weight,μ_sq]
  ring

end

/-! ## Pointwise frequency identity, joint continuity, and absolute convergence of the derivative -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {i j k J : ℕ} {A B C H R S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}
open TimeAlgebra
variable {X : ℝ → ℝ} {F : ℝ → ℝ → ℂ} {ℓ : ℕ}
variable {Y : ℝ → ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ} {q : ℝ}

theorem Slices.weighted (h : Slices N A S (weight ℓ k N) G) (n : 2≤N) (r : k+48≤J)
    (v : Parameters.Control J N B c d l) (a : 2≤k) (m : ℓ≤2) :
    Swept d l G (cost J k N B c A S) (weight ℓ k N) := by
  apply h.combine n (by omega) v (weight_le_one m k N) (weight_integrable n a m)
  intro ξ q
  exact sweep_estimate n r v h.scale (fun η => h.bound η q) h.size (h.cont_at q)
    (by omega) m ξ

theorem scaled_int (n : 2≤N) (a : 2≤k) (w : Continuous U)
    (b : ∀ ξ, ‖U ξ‖≤A*envelope k N ξ) : Integrable (fun ξ => frequency ξ*U ξ) := by
  apply ((weight_integrable n a le_rfl).const_mul A).mono'
    (frequency_cont.mul w).aestronglyMeasurable
  refine Eventually.of_forall fun ξ => ?_
  rw [Pi.mul_apply,norm_mul,weight,μ_sq]
  apply (mul_le_mul (frequency_upper _) (b ξ) (norm_nonneg _) (by positivity)).trans_eq
  ring

theorem Swept.section_cont (h : Swept d l G A X) (q : ℝ) :
    Continuous (fun ξ => spectrum d l G ξ q) := by
  have a : Continuous (fun ξ : ℝ => (ξ,q)) := continuous_id.prodMk continuous_const
  exact h.joint.comp a

theorem Swept.nonneg (h : Swept d l G A (envelope k N)) : 0≤A := by
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h.bound 0 0)) (envelope_pos _ _ _)

theorem Slices.frequency_id (h : Slices N A S (envelope k N) G) (n : 2≤N)
    (r : 49≤J) (v : Parameters.Control J N B c d l) (a : 2≤k) (ξ q : ℝ) :
    correction 1 d l G ξ q =
      frequency ξ*spectrum d l G ξ q - spectrum d l (incoming G) ξ q := by
  have p : 1≤N := by linarith
  have m := rate_one (cap_one J c) J
  have b := h.packets p (by omega) v (envelope_one _ _) q
  have z := h.weighted_input.packets p (by omega) v (weight_le_one le_rfl k N) q
  exact exact_shift ((b.dominated n m r (envelope_integrable n (by omega))).rows ξ)
    ((z.dominated n m r (weight_integrable n a le_rfl)).rows ξ)

theorem Slices.change (h : Slices N A S (envelope k N) G) (n : 2≤N)
    (r : k+48≤J) (v : Parameters.Control J N B c d l) (a : 2≤k) :
    Continuous (Function.uncurry (correction 1 d l G)) ∧
      ∀ q, Integrable (fun ξ => correction 1 d l G ξ q) := by
  have f := h.base n r v (by omega)
  have b := h.weighted_input.weighted n r v a le_rfl
  change Continuous (fun z : ℝ × ℝ => correction 1 d l G z.1 z.2) ∧ _
  simp only [h.frequency_id n (by omega) v a]
  refine ⟨((frequency_cont.comp continuous_fst).mul f.joint).sub b.joint,fun q => ?_⟩
  have i := scaled_int n a (f.section_cont q) (fun ξ => f.bound ξ q)
  exact i.sub (b.integrable q)

end

/-! ## Temporal differentiation and the exact mass correction without differentiating a spatial solver -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {i j k J : ℕ} {A B C H R S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}
open TimeAlgebra
variable {X : ℝ → ℝ} {F : ℝ → ℝ → ℂ} {ℓ : ℕ}
variable {Y : ℝ → ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ} {q : ℝ}

def realize (d : ℝ → ℝ) (G : ℝ → ℝ → ℝ → ℂ) (t q : ℝ) :=
  inverse (fun η => G η q (d t)) t

def defect (d : ℝ → ℝ) (l : ℝ) (G : ℝ → ℝ → ℝ → ℂ) (t q : ℝ) :=
  inverse (fun ξ => correction 1 d l G ξ q) t

def primitive (d : ℝ → ℝ) (l : ℝ) (G : ℝ → ℝ → ℝ → ℂ) (ξ q : ℝ) :=
  correction 1 d l G ξ q / frequency ξ

theorem Slices.time (h : Slices N A S (envelope k N) G) (n : 2≤N)
    (r : k+48≤J) (v : Parameters.Control J N B c d l) (a : 2≤k) (t q : ℝ) :
    HasDerivAt (fun s => realize d G s q)
      (realize d (incoming G) t q + defect d l G t q - 1/2 * realize d G t q) t := by
  have f := h.base n r v (by omega)
  have b := h.weighted_input.weighted n r v a le_rfl
  have i := scaled_int n a (f.section_cont q) (fun ξ => f.bound ξ q)
  have u := shifted_deriv (f.integrable q) i t
  have j := (h.change n r v a).2 q
  have z : (fun ξ => frequency ξ*spectrum d l G ξ q) =
      fun ξ => spectrum d l (incoming G) ξ q + correction 1 d l G ξ q := by
    funext ξ
    rw [h.frequency_id n (by omega) v a,add_sub_cancel]
  rw [z,inverse_add (b.integrable q) j,b.exact_at] at u
  rw [show inverse (fun ξ => spectrum d l G ξ q) = fun s => realize d G s q
    from funext fun s => f.exact_at s q] at u
  exact u

theorem primitive_joint (c : Continuous (Function.uncurry (correction 1 d l G))) :
    Continuous (Function.uncurry (primitive d l G)) :=
  c.div (frequency_cont.comp continuous_fst) (fun _ => frequency_ne _)

theorem primitive_time (j : Integrable (fun ξ => correction 1 d l G ξ q)) (t : ℝ) :
    HasDerivAt (inverse (fun ξ => primitive d l G ξ q))
      (defect d l G t q - 1/2 * inverse (fun ξ => primitive d l G ξ q) t) t := by
  have i : Integrable (fun ξ => primitive d l G ξ q) := by
    have m : AEStronglyMeasurable (fun ξ => primitive d l G ξ q) :=
      by
        simp only [primitive,div_eq_mul_inv]
        exact j.aestronglyMeasurable.mul (frequency_cont.inv₀ frequency_ne).aestronglyMeasurable
    apply (j.norm.const_mul 3).mono' m
    refine Eventually.of_forall fun ξ => ?_
    rw [primitive,norm_div,div_le_iff₀ (norm_pos_iff.mpr (frequency_ne _))]
    have y := frequency_bound ξ
    linarith only [mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (abs_nonneg ξ)).trans y)
        (norm_nonneg (correction 1 d l G ξ q))]
  have b : (fun ξ => frequency ξ*primitive d l G ξ q) = fun ξ => correction 1 d l G ξ q :=
    funext fun ξ => mul_div_cancel₀ _ (frequency_ne ξ)
  have u := shifted_deriv i (by rw [b]; exact j) t
  rw [b] at u
  exact u

theorem Slices.corrected (h : Slices N A S (envelope k N) G) (n : 2≤N)
    (r : k+48≤J) (v : Parameters.Control J N B c d l) (a : 2≤k) (t q : ℝ) :
    let H := fun s => realize d G s q - inverse (fun ξ => primitive d l G ξ q) s
    HasDerivAt H (realize d (incoming G) t q - 1/2 * H t) t := by
  dsimp only
  have b := (h.time n r v a t q).sub (primitive_time ((h.change n r v a).2 q) t)
  rw [show realize d (incoming G) t q + defect d l G t q - 1/2 * realize d G t q -
      (defect d l G t q - 1/2 * inverse (fun ξ => primitive d l G ξ q) t) =
      realize d (incoming G) t q - 1/2 * (realize d G t q -
        inverse (fun ξ => primitive d l G ξ q) t) by ring] at b
  exact b

end

/-! ## Application to the two differentiated rows of the full high-frequency solve -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {n i j k J : ℕ} {A B C H S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
open SlowHeat
variable {d : ℝ → ℝ} {c : ℕ → ℝ}
open MovingDensity
variable {x y K : ℝ} {w : ℂ} {P : Split}
variable {m δ : ℝ} {D : ℝ → Split} {X : ℝ → ℝ}
variable {G : ℝ → ℝ → ℝ → ℂ} {L : ℝ} {ℓ : ℕ}

theorem Lines.unweighted (h : Lines D (fun η => K*high N (envelope k N) η))
    (p : 0≤K) (t : Thin N w) :
    Slices N (ceiling N*K) (budget N) (envelope k N) (fullSlot D .y) ∧
    Slices N (4*(ceiling N*K)) (budget N) (envelope k N) (scaledMass N D) := by
  exact ⟨(h.height_slices p t).widen (fun η =>
      (high_le (negative_pos _ _ _ _).le).trans (negative_le _ _ _ η)),
    (h.mass_slices p t).widen (fun η => high_le (envelope_pos _ _ η).le)⟩

theorem Lines.high_time (h : Lines D (fun η => K*high N (envelope k N) η))
    (p : 0≤K) (b : Thin N w) (n : 2≤N) (r : k+48≤J)
    (v : Parameters.Control J N B c d l) (a : 2≤k) (t q : ℝ) :
    let Y := fullSlot D .y
    let M := scaledMass N D
    let H := fun s => realize d M s q - TimeFourier.inverse (fun ξ => primitive d l M ξ q) s
    HasDerivAt (fun s => realize d Y s q)
      (realize d (incoming Y) t q + defect d l Y t q - 1/2 * realize d Y t q) t ∧
    HasDerivAt H (realize d (incoming M) t q - 1/2 * H t) t ∧
    Continuous (Function.uncurry (correction 1 d l Y)) ∧
    Continuous (Function.uncurry (primitive d l M)) := by
  obtain ⟨f,m⟩ := h.unweighted p b
  exact ⟨f.time n r v a t q,m.corrected n r v a t q,
    (f.change n r v a).1,primitive_joint (m.change n r v a).1⟩

end

end TimeSynthesis

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TimeSynthesis.inverse_deriv
#print axioms MigrationGeometry.Carrier.TimeSynthesis.shifted_deriv
#print axioms MigrationGeometry.Carrier.TimeSynthesis.shifts_scale
#print axioms MigrationGeometry.Carrier.TimeSynthesis.exact_shift
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Slices.weighted_input
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Slices.frequency_id
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Slices.change
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Slices.time
#print axioms MigrationGeometry.Carrier.TimeSynthesis.primitive_time
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Slices.corrected
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Lines.high_time
