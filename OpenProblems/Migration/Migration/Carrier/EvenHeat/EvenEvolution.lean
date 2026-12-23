import Migration.Carrier.EvenHeat.EvenReconstruction
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # The exact reflected even heat equation and its mixed derivatives on the closed past -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace EvenHeat

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open SlowHeat.Reflection TimeFourier
variable {J a : ℕ}

def angular (a i : ℕ) (q : ℝ) := harmonic i^a * cos (harmonic i*q + a*(π/2))

def term (u : ℝ → ℝ) (J j a i : ℕ) (t q : ℝ) :=
  jet J j (rate i) t * (coef u i * angular a i q)

def field (u : ℝ → ℝ) (J j a : ℕ) (t q : ℝ) := ∑' i, term u J j a i t q

def majorant (u : ℝ → ℝ) (J j a i : ℕ) :=
  cost J j * (harmonic i^(2*j+a) * |coef u i|)

theorem angular_bound (a i : ℕ) (q : ℝ) : |angular a i q| ≤ harmonic i^a := by
  have := harmonic_pos i
  rw [angular,abs_mul,abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)

theorem angular_q (a i : ℕ) (q : ℝ) : HasDerivAt (angular a i) (angular (a+1) i q) q := by
  have c := (((hasDerivAt_id' q).const_mul (harmonic i)).add_const ((a:ℝ)*(π/2))).cos
  apply (c.const_mul (harmonic i^a)).congr_deriv
  rw [angular,Nat.cast_succ,add_mul,one_mul,←add_assoc,cos_add_pi_div_two]
  ring

theorem term_le (u : ℝ → ℝ) (J j a i : ℕ) (t q : ℝ) :
    ‖term u J j a i t q‖ ≤ majorant u J j a i := by
  have p := harmonic_pos i
  have b := zero_le_one.trans (rate_ge i)
  have z := zero_le_one.trans (cost_ge J j)
  have l : |jet J j (rate i) t| ≤ cost J j * (harmonic i ^ 2)^j := by
    apply (jet_bound J j b t).trans
    apply mul_le_mul_of_nonneg_left _ z
    apply le_trans _ (pow_le_pow_left₀ b (rate_le i) j)
    exact mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  rw [term,Real.norm_eq_abs,abs_mul,abs_mul,majorant,pow_add,pow_mul]
  exact (mul_le_mul l (mul_le_mul_of_nonneg_left (angular_bound _ _ _) (abs_nonneg _))
    (by positivity) (by positivity)).trans_eq (by ring)

theorem term_cont (u : ℝ → ℝ) (h : j≤J) (a i : ℕ) :
    Continuous (Function.uncurry (term u J j a i)) := by
  have c := SlowHeat.Reflection.continuous h (rate i)
  unfold Function.uncurry term angular
  fun_prop

namespace Regular

theorem major (d : Regular u) (J j a : ℕ) : Summable (majorant u J j a) :=
  (d.rapid _).mul_left _

theorem sum (d : Regular u) (J j a : ℕ) (t q : ℝ) : Summable (fun i => term u J j a i t q) :=
  (d.major J j a).of_norm_bounded (fun i => term_le u J j a i t q)

theorem continuous (d : Regular u) (h : j≤J) (a : ℕ) :
    Continuous (Function.uncurry (field u J j a)) :=
  continuous_tsum (term_cont u h a) (d.major J j a) (fun i z => term_le u J j a i z.1 z.2)

end Regular

end

/-! ## Joint regularity of the even heat solution including the reflection seam -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open SlowHeat.Reflection TimeFourier
variable {J a : ℕ}

def dt := ContinuousLinearMap.fst ℝ ℝ ℝ
def dq := ContinuousLinearMap.snd ℝ ℝ ℝ

def differential (u : ℝ → ℝ) (J j a i : ℕ) (x : ℝ × ℝ) :=
  term u J (j+1) a i x.1 x.2 • dt + term u J j (a+1) i x.1 x.2 • dq

theorem term_deriv (u : ℝ → ℝ) (w : j<J) (a i : ℕ) (x : ℝ × ℝ) :
    HasFDerivAt (Function.uncurry (term u J j a i)) (differential u J j a i x) x := by
  have r := (SlowHeat.Reflection.derivative w (rate i) x.1).comp_hasFDerivAt x
    (hasFDerivAt_fst (𝕜:=ℝ))
  have s := ((angular_q a i x.2).const_mul (coef u i)).comp_hasFDerivAt x
    (hasFDerivAt_snd (𝕜:=ℝ))
  apply (r.mul s).congr_fderiv
  simp only [differential,term,Function.comp_apply,dt,dq,smul_smul]
  rw [add_comm,mul_comm (coef u i * angular a i x.2)]

def differential_bound (u : ℝ → ℝ) (J j a i : ℕ) :=
  majorant u J (j+1) a i * ‖dt‖ + majorant u J j (a+1) i * ‖dq‖

theorem differential_le (u : ℝ → ℝ) (J j a i : ℕ) (x : ℝ × ℝ) :
    ‖differential u J j a i x‖ ≤ differential_bound u J j a i := by
  unfold differential differential_bound
  apply norm_add_le_of_le <;> rw [norm_smul] <;>
    exact mul_le_mul_of_nonneg_right (term_le _ _ _ _ _ _ _) (norm_nonneg _)

namespace Regular

theorem hasFDeriv (d : Regular u) (w : j<J) (a : ℕ) (x : ℝ × ℝ) :
    HasFDerivAt (Function.uncurry (field u J j a))
      (field u J (j+1) a x.1 x.2 • dt + field u J j (a+1) x.1 x.2 • dq) x := by
  have r := d.sum J (j+1) a x.1 x.2
  have s := d.sum J j (a+1) x.1 x.2
  have c : Summable (differential_bound u J j a) :=
    ((d.major _ _ _).mul_right ‖dt‖).add ((d.major _ _ _).mul_right ‖dq‖)
  have h := hasFDerivAt_tsum (x₀:=(0,0)) c (term_deriv u w a) (differential_le _ _ _ _)
    (d.sum J j a 0 0) x
  apply h.congr_fderiv
  simp only [differential,field,(r.smul_const dt).tsum_add (s.smul_const dq),
    r.tsum_smul_const,s.tsum_smul_const]

theorem joint (d : Regular u) (w : j+k≤J) (a : ℕ) :
    ContDiff ℝ k (Function.uncurry (field u J j a)) := by
  induction k generalizing j a with
  | zero => exact contDiff_zero.mpr (d.continuous w a)
  | succ k ih =>
    have h : j<J := by omega
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (d.hasFDeriv h a x).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (Function.uncurry (field u J j a)) = fun x =>
      field u J (j+1) a x.1 x.2 • dt + field u J j (a+1) x.1 x.2 • dq from
        funext fun x => (d.hasFDeriv h a x).fderiv]
    exact ((ih (j:=j+1) (by omega) a).smul contDiff_const).add
      ((ih (j:=j) (by omega) (a+1)).smul contDiff_const)

end Regular

end

/-! ## The signed heat equation on the closed past and the exact mean-free terminal trace -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open SlowHeat.Reflection TimeFourier
variable {J a : ℕ}

theorem angular_zero (i : ℕ) (q : ℝ) : angular 0 i q = cos (harmonic i*q) := by
  simp [angular]

theorem angular_first (i : ℕ) (q : ℝ) :
    angular 1 i q = -(harmonic i * sin (harmonic i*q)) := by
  simp [angular,cos_add_pi_div_two]

theorem angular_next (a i : ℕ) (q : ℝ) :
    angular (a+2) i q = -(harmonic i^2 * angular a i q) := by
  rw [angular,angular,Nat.cast_add,Nat.cast_ofNat,add_mul,show 2*(π/2)=π by ring,
    ←add_assoc,cos_add_pi,pow_add]
  ring

theorem term_law (h : t≤0) (u : ℝ → ℝ) (J j a i : ℕ) (q : ℝ) :
    term u J (j+1) a i t q = -term u J j (a+2) i t q - term u J j a i t q := by
  simp only [term,past_jet _ _ _ h,pow_succ,angular_next,
    show rate i = harmonic i^2-1 from rfl]
  ring

namespace Regular

theorem spatial (d : Regular u) (J j a : ℕ) (t q : ℝ) :
    HasDerivAt (field u J j a t) (field u J j (a+1) t q) q := by
  apply hasDerivAt_tsum (g:=fun i y => term u J j a i t y)
    (g':=fun i y => term u J j (a+1) i t y) (d.major J j (a+1)) _ _ (d.sum J j a t 0)
  · exact fun i y => ((angular_q a i y).const_mul (coef u i)).const_mul _
  exact fun i y => term_le _ _ _ _ _ _ _

theorem temporal (d : Regular u) (w : j<J) (a : ℕ) (t q : ℝ) :
    HasDerivAt (fun s => field u J j a s q) (field u J (j+1) a t q) t := by
  apply hasDerivAt_tsum (g:=fun i y => term u J j a i y q)
    (g':=fun i y => term u J (j+1) a i y q) (d.major J (j+1) a) _ _ (d.sum J j a 0 q)
  · exact fun i y => (SlowHeat.Reflection.derivative w _ y).mul_const _
  exact fun i y => term_le _ _ _ _ _ _ _

theorem terminal (d : Regular u) (J : ℕ) (q : ℝ) :
    field u J 0 0 0 q = u q - mean u := by
  simp only [field,term,angular_zero,past_jet _ _ _ (le_refl (0:ℝ)),pow_zero,mul_zero,exp_zero,
    one_mul]
  exact (d.recovery q).tsum_eq

theorem equation (d : Regular u) (w : j<J) (h : t≤0) (a : ℕ) (q : ℝ) :
    deriv (fun s => field u J j a s q) t =
      -iteratedDeriv 2 (field u J j a t) q - field u J j a t q := by
  rw [(d.temporal w _ _ _).deriv,show (2:ℕ)=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,
    show deriv (field u J j a t) = field u J j (a+1) t from
      funext fun q => (d.spatial _ _ _ _ q).deriv,(d.spatial _ _ _ _ _).deriv]
  simp only [field,term_law h u J j a,((d.sum J j (a+2) t q).neg).tsum_sub (d.sum J j a t q),
    tsum_neg]

end Regular

end

end EvenHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.EvenHeat.Regular.continuous
#print axioms MigrationGeometry.Carrier.EvenHeat.Regular.sum
#print axioms MigrationGeometry.Carrier.EvenHeat.Regular.joint
#print axioms MigrationGeometry.Carrier.EvenHeat.Regular.terminal
#print axioms MigrationGeometry.Carrier.EvenHeat.Regular.equation
