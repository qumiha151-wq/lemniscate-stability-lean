import Migration.Carrier.HeatFourier.OddSpectrum

/-! # The reflected odd solution, its exact derivatives and the global estimates of (4.9) -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace HeatFourier

section
open TimeFourier SlowHeat Finset
variable {J k j i : ℕ} {α N r s ξ t : ℝ}
namespace Odd
variable (B : Band) {D e q : ℝ} {φ : ℕ → ℝ → ℝ} {v : ℕ → ℝ}

def field (J : ℕ) (e D : ℝ) (φ : ℕ → ℝ → ℝ) (t q : ℝ) :=
  B.limit e D * φ 0 q + transient B J 0 D φ t q

theorem field_sum (J : ℕ) (e D t q : ℝ) (φ : ℕ → ℝ → ℝ) :
    field B J e D φ t q = e * φ 0 q + ∑ i∈range B.m,
      Reflection.atom J (rate i) t * (weight B D i * φ i q) := by
  unfold field transient
  rw [←split B,rate_zero,Reflection.stationary]
  simp only [weight,B.first,Band.limit,Reflection.atom]
  ring

theorem past_sum (J : ℕ) (h : t≤0) (e D q : ℝ) (φ : ℕ → ℝ → ℝ) :
    field B J e D φ t q = e * φ 0 q + D/B.L * ∑ i∈range B.m, B.amp t i * φ i q := by
  rw [field_sum,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Reflection.past_atom _ _ h,weight,Band.amp]
  ring

theorem origin (J : ℕ) (e D t : ℝ) : field B J e D slope t 0 = B.thick J e D t := by
  rw [field_sum,B.thick_eq]
  simp only [slope,mul_zero,cos_zero,mul_one,show mode 0=1 by norm_num [mode]]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold weight Band.mass
  ring

theorem quotient_identity (J : ℕ) (e D t q : ℝ) :
    sin q * transient B J 0 D ratio t q =
      field B J e D slope t q - B.thick J e D t * cos q := by
  rw [←origin,field,field]
  have z : slope 0 q = cos q := by simp [slope,mode]
  have u : slope 0 0 = 1 := by simp [slope,mode]
  rw [u,z,mul_one,add_mul,add_sub_add_left_eq_sub]
  simp only [transient,mul_sum,sum_mul,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have d : slope i 0 = mode i := by simp [slope]
  rw [d,mul_left_comm,mul_left_comm (sin q),ratio_eq]
  ring

theorem past (J : ℕ) (h : t≤0) (e D q : ℝ) :
    field B J e D height t q = B.U e D t q ∧
    field B J e D slope t q = B.Z e D t q ∧
    field B J e D bend t q = B.Zq e D t q := by
  simp only [past_sum B J h,height,slope,bend,show mode 0=1 by norm_num [mode],
    one_mul,one_pow,Band.U,Band.Z,Band.Zq,mul_neg,sum_neg_distrib]
  refine ⟨trivial,?_,?_⟩
  · congr 2
    apply sum_congr rfl
    intro i _
    ring
  · rw [sub_eq_add_neg]
    congr 3
    apply sum_congr rfl
    intro i _
    ring

end Odd

end

/-! ## Verify the spatial and temporal derivatives of the actual extension -/

section
open TimeFourier SlowHeat Finset
variable {J k j i : ℕ} {α N r s ξ t : ℝ}
namespace Odd
variable (B : Band) {D e q : ℝ} {φ : ℕ → ℝ → ℝ} {v : ℕ → ℝ}

theorem dq {ψ : ℕ → ℝ → ℝ} (h : ∀ i, HasDerivAt (φ i) (ψ i q) q)
    (J : ℕ) (e D t : ℝ) :
    HasDerivAt (field B J e D φ t) (field B J e D ψ t q) q := by
  apply HasDerivAt.add ((h 0).const_mul (B.limit e D))
  exact HasDerivAt.fun_sum fun i _ =>
    ((h i).const_mul (weight B D i)).const_mul (Reflection.jet J 0 (rate i) t)

theorem height_q (J : ℕ) (e D t q : ℝ) :
    HasDerivAt (field B J e D height t) (field B J e D slope t q) q := by
  apply dq B
  intro i
  apply ((hasDerivAt_id' q).const_mul (mode i)).sin.congr_deriv
  unfold slope
  ring

theorem slope_q (J : ℕ) (e D t q : ℝ) :
    HasDerivAt (field B J e D slope t) (field B J e D bend t q) q := by
  apply dq B
  intro i
  apply (((hasDerivAt_id' q).const_mul (mode i)).cos.const_mul (mode i)).congr_deriv
  unfold bend
  ring

theorem transient_t (h : j<J) (D t q : ℝ) (φ : ℕ → ℝ → ℝ) :
    HasDerivAt (fun u => transient B J j D φ u q) (transient B J (j+1) D φ t q) t := by
  apply HasDerivAt.fun_sum (A:=fun i u =>
    Reflection.jet J j (rate i) u * (weight B D i * φ i q))
  intro i _
  exact (Reflection.derivative h _ t).mul_const _

theorem field_t (h : 0<J) (e D t q : ℝ) (φ : ℕ → ℝ → ℝ) :
    HasDerivAt (fun u => field B J e D φ u q) (transient B J 1 D φ t q) t :=
  (transient_t B h D t q φ).const_add _

theorem slope_t (J : ℕ) (h : t≤0) (e D q : ℝ) :
    transient B J 1 D slope t q = deriv (fun u => B.Z e D u q) t := by
  rw [(B.Z_t _ _ _ _).deriv,←split B,rate_zero,zero_mul,zero_mul,zero_mul,zero_add,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Reflection.past_jet _ _ _ h,weight,slope,Band.amp]
  ring

end Odd

end

/-! ## All global bounds in the normalization of (4.9) -/

section
open TimeFourier SlowHeat Finset
variable {J k j i : ℕ} {α N r s ξ t : ℝ}
namespace Odd
variable (B : Band) {D e q : ℝ} {φ : ℕ → ℝ → ℝ} {v : ℕ → ℝ}

/-- Subtract just the stationary harmonic, even in the weighted estimates. -/
theorem global (p : 0≤D) (a : α∈Set.Icc (0:ℝ) (1/2)) (n : 2≤N)
    (u : B.cap ≤ N^2) (l : 1≤k) (w : k+1≤J) (e : ℝ) :
    Records k N α (budget J k * (4*D/B.m))
      (fun t q => field B J e D height t q - B.limit e D * sin q) (density B J 0 α D height) ∧
    Records k N α (budget J k * D)
      (fun t q => field B J e D slope t q - B.limit e D * cos q) (density B J 0 α D slope) ∧
    Records k N α (budget J k * (2*B.m*D))
      (fun t q => field B J e D bend t q + B.limit e D * sin q) (density B J 0 α D bend) ∧
    Records k N α (budget J k * (2*B.m*D))
      (transient B J 0 D ratio) (density B J 0 α D ratio) ∧
    Records k N α (budget J k * B.cap * D)
      (fun t q => deriv (fun x => field B J e D slope x q) t) (density B J 1 α D slope) := by
  have z : 0+k ≤ J := by omega
  have y : 1+k ≤ J := by omega
  simp only [field,show ∀ q, height 0 q = sin q from by simp [height,mode],
    show ∀ q, slope 0 q = cos q from by simp [slope,mode],
    show ∀ q, bend 0 q = -sin q from by simp [bend,mode], add_sub_cancel_left,
    mul_neg,neg_add_cancel_comm]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [pow_zero,mul_one] using height_estimate B p a n u l z
  · simpa only [pow_zero,mul_one] using slope_estimate B p a n u l z
  · simpa only [pow_zero,mul_one] using bend_estimate B p a n u l z
  · simpa only [pow_zero,mul_one] using ratio_estimate B p a n u l z
  have h : 0<J := by omega
  have v := slope_estimate B p a n u l y
  rw [pow_one] at v
  apply v.congr
  intro t q
  simpa only [field,show slope 0 q = cos q by simp [slope,mode]] using
    (field_t B h e D t q slope).deriv.symm

end Odd

end

end HeatFourier

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.HeatFourier.Odd.origin
#print axioms MigrationGeometry.Carrier.HeatFourier.Odd.quotient_identity
#print axioms MigrationGeometry.Carrier.HeatFourier.Odd.past
#print axioms MigrationGeometry.Carrier.HeatFourier.Odd.slope_t
#print axioms MigrationGeometry.Carrier.HeatFourier.Odd.height_q
#print axioms MigrationGeometry.Carrier.HeatFourier.Odd.slope_q
#print axioms MigrationGeometry.Carrier.HeatFourier.Odd.field_t
#print axioms MigrationGeometry.Carrier.HeatFourier.Odd.global
