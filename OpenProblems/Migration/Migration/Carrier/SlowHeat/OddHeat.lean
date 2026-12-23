import Migration.Carrier.SlowHeat.OddModes

/-! # The odd heat solution of (4.8), its strict gap and both turning slopes -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace SlowHeat

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
namespace Band
variable (B : Band)

def amp (t : ℝ) (i : ℕ) := B.a i * exp (rate i*t)
def U (e D t q : ℝ) := e*sin q +
  D/B.L * ∑ i ∈ range B.m, B.amp t i * sin (mode i*q)
def Z (e D t q : ℝ) := e*cos q +
  D/B.L * ∑ i ∈ range B.m, mode i * B.amp t i * cos (mode i*q)
def Zq (e D t q : ℝ) := -(e*sin q) -
  D/B.L * ∑ i ∈ range B.m, mode i^2 * B.amp t i * sin (mode i*q)
def d (e D t : ℝ) := B.Z e D t 0

theorem amp_nonneg (t : ℝ) (i : ℕ) : 0≤B.amp t i :=
  mul_nonneg (B.nonneg i) (exp_pos _).le

theorem amp_le (h : t≤0) (i : ℕ) : B.amp t i ≤ B.a i :=
  mul_le_of_le_one_right (B.nonneg _)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (rate_nonneg _) h))

theorem amp_decreasing (h : t≤0) : Antitone (B.amp t) := by
  intro i j k
  exact mul_le_mul (B.mono k)
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_right (rate_mono k) h))
    (exp_pos _).le (B.nonneg _)

theorem lower (p : 0≤D) (h : t≤0) (u : q∈Ioo 0 π) (e : ℝ) : e*sin q ≤ B.U e D t q :=
  le_add_of_nonneg_right (mul_nonneg (div_nonneg p B.L_pos.le)
    (odd_sum_nonneg _ (B.amp_decreasing h) (B.amp_nonneg t) B.m u))

theorem U_odd (e D t q : ℝ) : B.U e D t (-q) = -B.U e D t q := by
  simp only [U,mul_neg,sin_neg,sum_neg_distrib]
  ring

theorem U_mirror (e D t q : ℝ) : B.U e D t (π-q) = B.U e D t q := by
  rw [U,U,sin_pi_sub]
  have m (i : ℕ) : sin (mode i*(π-q)) = sin (mode i*q) := by
    rw [show mode i * (π-q) = π-mode i*q + i*(2*π) by unfold mode; ring,
      sin_add_nat_mul_two_pi,sin_pi_sub]
  simp only [m]

theorem U_gap (p : 0≤D) (h : t≤0) (u : q∈Ioo 0 π) (e : ℝ) :
    2*e*sin q ≤ B.U e D t q - B.U e D t (-q) := by
  rw [B.U_odd]
  linarith [B.lower p h u e]

end Band

end

/-! ## Exact heat equation for the odd profile in both variables -/

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
namespace Band
variable (B : Band)

theorem U_smooth (e D : ℝ) : ContDiff ℝ ∞ (fun x : ℝ × ℝ => B.U e D x.1 x.2) := by
  unfold U amp
  apply ContDiff.add (by fun_prop)
  apply ContDiff.mul contDiff_const
  exact ContDiff.sum fun _ _ => by fun_prop

theorem U_q (e D t q : ℝ) : HasDerivAt (B.U e D t) (B.Z e D t q) q := by
  unfold U Z
  apply HasDerivAt.add ((hasDerivAt_sin q).const_mul e)
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum (A:=fun i x => B.amp t i * sin (mode i*x))
  intro i _
  apply (((hasDerivAt_id' q).const_mul (mode i)).sin.const_mul _).congr_deriv
  ring

theorem Z_q (e D t q : ℝ) : HasDerivAt (B.Z e D t) (B.Zq e D t q) q := by
  have s : HasDerivAt (fun x => ∑ i ∈ range B.m, mode i * B.amp t i * cos (mode i*x))
      (-(∑ i ∈ range B.m, mode i^2 * B.amp t i * sin (mode i*q))) q := by
    rw [←Finset.sum_neg_distrib]
    apply HasDerivAt.fun_sum (A:=fun i x => mode i * B.amp t i * cos (mode i*x))
    intro i _
    apply (((hasDerivAt_id' q).const_mul (mode i)).cos.const_mul _).congr_deriv
    ring
  apply (((hasDerivAt_cos q).const_mul e).add (s.const_mul (D/B.L))).congr_deriv
  unfold Zq
  ring

theorem U_t (e D t q : ℝ) :
    HasDerivAt (fun u => B.U e D u q) (-B.Zq e D t q - B.U e D t q) t := by
  have s : HasDerivAt (fun u => ∑ i ∈ range B.m, B.amp u i * sin (mode i*q))
      (∑ i ∈ range B.m, (mode i^2 * B.amp t i * sin (mode i*q) - B.amp t i * sin (mode i*q))) t := by
    apply HasDerivAt.fun_sum (A:=fun i u => B.amp u i * sin (mode i*q))
    intro i _
    have r := ((hasDerivAt_id' t).const_mul (rate i)).exp
    apply ((r.const_mul (B.a i)).mul_const (sin (mode i*q))).congr_deriv
    unfold amp rate
    ring
  apply ((s.const_mul (D/B.L)).const_add (e*sin q)).congr_deriv
  rw [sum_sub_distrib,Zq,U]
  ring

theorem equation (e D t q : ℝ) :
    deriv (fun u => B.U e D u q) t = -deriv (deriv (B.U e D t)) q - B.U e D t q := by
  rw [(B.U_t e D t q).deriv,funext fun x => (B.U_q e D t x).deriv,(B.Z_q e D t q).deriv]

end Band

end

/-! ## Height cost and exact slopes at the two tips -/

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
namespace Band
variable (B : Band)

theorem U_size (p : 0≤D) (h : t≤0) (e q : ℝ) :
    |B.U e D t q - e*sin q| ≤ 4*D/B.m := by
  have m : 0<(B.m:ℝ) := by exact_mod_cast B.pos
  have j := div_nonneg p B.L_pos.le
  rw [U,add_sub_cancel_left,abs_mul,abs_of_nonneg j]
  have w : |∑ i ∈ range B.m, B.amp t i * sin (mode i*q)| ≤ (B.m:ℝ) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans (b:=∑ _i ∈ range B.m, (1:ℝ))
    · apply sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (B.amp_nonneg t _)]
      exact (mul_le_of_le_one_right (B.amp_nonneg _ _) (abs_sin_le_one _)).trans
        ((B.amp_le h _).trans (B.le _))
    · simp
  apply (mul_le_mul_of_nonneg_left w j).trans
  rw [div_mul_eq_mul_div,div_le_div_iff₀ B.L_pos m]
  linarith only [mul_le_mul_of_nonneg_left B.L_lower p]

theorem thickness (e D t : ℝ) :
    B.d e D t = e + D/B.L * ∑ i ∈ range B.m, mode i * B.amp t i := by
  simp [d,Z]

theorem tip (e D : ℝ) : B.d e D 0 = e+D := by
  rw [B.thickness]
  simp only [amp,mul_zero,exp_zero,mul_one]
  rw [show ∑ i ∈ range B.m, mode i * B.a i = B.L from rfl,div_mul_cancel₀ _ B.L_pos.ne']

theorem Z_mirror (e D t q : ℝ) : B.Z e D t (π-q) = -B.Z e D t q := by
  have a := (B.U_q e D t (π-q)).comp q ((hasDerivAt_id' q).const_sub π)
  have i : B.U e D t ∘ (fun y => π-y) = B.U e D t := funext (B.U_mirror _ _ _)
  rw [i] at a
  linarith [a.unique (B.U_q _ _ _ _)]

theorem ends (e D t : ℝ) :
    deriv (B.U e D t) 0 = B.d e D t ∧ deriv (B.U e D t) π = -B.d e D t := by
  rw [(B.U_q e D t _).deriv,(B.U_q e D t _).deriv]
  exact ⟨rfl,by simpa only [sub_zero,d] using B.Z_mirror e D t 0⟩

end Band

end

end SlowHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SlowHeat.Band.U_gap
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.lower
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.equation
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.U_smooth
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.U_size
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.ends
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.tip
