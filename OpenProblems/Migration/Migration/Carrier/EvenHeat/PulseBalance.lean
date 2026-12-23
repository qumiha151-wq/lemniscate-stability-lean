import Migration.Carrier.EvenHeat.HalfGain
import Migration.Carrier.TimeFourier.PulseWindow

/-! # The estimates (4.10), fast trace and constant shift for the actual pulse -/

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
open SlowHeat.Reflection TimeFourier HeatFourier
variable {J P : ℕ} {l B : ℝ}
open Pulse
namespace Background
variable (F : Family) {κ : ℝ}

theorem regular (a : |l|≤F.ε) : Regular (F.gain l) :=
  ⟨F.gain_smooth a,(F.switch_symm l).1.period,fun q => ((F.switch_symm l).1 q).1⟩

theorem gain_size (j : ℕ) : ∃ B : ℝ, 0<B ∧ ∀ l : ℝ, |l|≤F.ε →
    ∀ q∈Icc (-(π/2)) (π/2), |iteratedDeriv j (F.gain l) q| ≤ B * |l|^3 := by
  have w : ContDiff ℝ ∞ F.A.weight := contDiff_sin.mul (F.A.shape_smooth.pow 3)
  have z : (j:WithTop ℕ∞)≤∞ := WithTop.coe_le_coe.mpr le_top
  obtain ⟨B,b⟩ := (isCompact_Icc (a:=-(π/2)) (b:=π/2)).exists_bound_of_continuousOn
    (w.continuous_iteratedDeriv j z).continuousOn
  obtain ⟨C,c,r⟩ := F.fifth j
  refine ⟨C * F.ε^2 + |B|/6 + 1,by positivity,fun l a q i => ?_⟩
  have d := r l a q
  change |iteratedDeriv j (F.gain l - fun x => l^3/6 * F.A.weight x) q| ≤ _ at d
  have y : ContDiff ℝ ∞ (fun x => l^3/6 * F.A.weight x) := contDiff_const.mul w
  rw [iteratedDeriv_sub ((F.gain_smooth a).of_le z).contDiffAt (y.of_le z).contDiffAt,
    iteratedDeriv_const_mul _ (w.of_le z).contDiffAt] at d
  have e := (abs_sub_abs_le_abs_sub _ _).trans d
  rw [abs_mul,abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<6)] at e
  have g : |iteratedDeriv j F.A.weight q| ≤ |B| :=
    (show |iteratedDeriv j F.A.weight q| ≤ B by simpa using b q i).trans (le_abs_self _)
  have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg l) a 2)
    (by positivity : 0≤C * |l|^3)
  linarith only [e,u,mul_le_mul_of_nonneg_left g (by positivity : 0≤|l|^3),pow_nonneg (abs_nonneg l) 3]

end Background

end

/-! ## Both Fourier estimates and the terminal identity for the actual pulse -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open SlowHeat.Reflection TimeFourier HeatFourier
variable {J P : ℕ} {l B : ℝ}
open Pulse
namespace Background
variable (F : Family) {κ : ℝ}
def price (J k : ℕ) := spreadCost J k (gain_size F (2*k+4)).choose

theorem price_pos (J k : ℕ) : 0 < price F J k :=
  mul_pos (fee_pos _) (mul_pos (by positivity) (gain_size F (2*k+4)).choose_spec.1)

theorem spread (a : |l|≤F.ε) (n : 2≤N) (w : k≤J) (h : 1≤k)
    (e : α∈Set.Icc (0:ℝ) (1/2)) :
    Global (balanced (F.gain l) N) k J α N 1 (price F J k * |l|^3 / N) :=
  (regular F a).spread n ((gain_size F _).choose_spec.2 l a) w h e

/-- The two even fields with the norms and constants of (4.10). -/
theorem estimates (a : |l|≤F.ε) (n : 2≤N) (b : 8≤N^(39/200:ℝ))
    (w : k≤J) (h : 1≤k) (e : α∈Set.Icc (0:ℝ) (1/2)) :
    Global (balanced (F.gain l) N) k J α N 1 (price F J k * |l|^3 / N) ∧
    Lift.Exact J k N α ∧
    ∀ t : ℝ, full (field (balanced (F.gain l) N) J 0 0 t) = 0 ∧
      full (field (Lift.initial N) J 0 0 t) = 0 :=
  ⟨spread F a n w h e,Lift.at_scale n b h w e,(regular F a).no_mean n b J⟩

def core (N l : ℝ) (J : ℕ) (t q : ℝ) := F.y l N t q + corrections (F.gain l) N J t q
def shift (N l : ℝ) := offset (F.gain l) N
def ripple (N l q : ℝ) := l/N * sin q * F.A.shape q * WaveFlow.initialShape (N*q)
def rem (N l q : ℝ) := N⁻¹^2 * F.trace l q

theorem symm (N l : ℝ) (J : ℕ) (t : ℝ) : Symmetry (core F N l J t) := by
  intro q
  obtain ⟨p,b⟩ := F.y_symm l N t q
  simp only [core,corrections,p,b,field_even,field_mirror,and_self]

theorem terminal {m : ℕ} (u : Even m) (a : |l|≤F.ε)
    (n : 2≤(m:ℝ)) (b : 8≤(m:ℝ)^(39/200:ℝ)) (J : ℕ) (q : ℝ) :
    core F m l J 0 q = shift F m l + F.gain l q/(2*m) + ripple F m l q +
      Lift.initial m q + rem F m l q := by
  have z := (regular F a).pair_terminal n b J q
  rw [core,F.at_switch u,shift,ripple,rem,div_eq_inv_mul l]
  linarith only [z]

end Background

end

/-! ## Fast trace and the two contributions to the error in the uniform shift -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open SlowHeat.Reflection TimeFourier HeatFourier
variable {J P : ℕ} {l B : ℝ}
open Pulse
namespace Background
variable (F : Family) {κ : ℝ}
theorem rem_smooth (a : |l|≤F.ε) (N : ℝ) : ContDiff ℝ ∞ (rem F N l) :=
  contDiff_const.mul (F.trace_smooth a)

theorem rem_size (j : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|≤F.ε → ∀ N q : ℝ,
    |iteratedDeriv j (rem F N l) q| ≤ C * |l| / N^2 := by
  obtain ⟨C,c,b⟩ := F.trace_size j
  refine ⟨C,c,fun l a N q => ?_⟩
  have z : (j:WithTop ℕ∞)≤∞ := WithTop.coe_le_coe.mpr le_top
  unfold rem
  rw [iteratedDeriv_const_mul _ ((F.trace_smooth a).of_le z).contDiffAt,
    abs_mul,abs_of_nonneg (sq_nonneg _),inv_pow,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (b l a q) (by positivity)

theorem shift_exact (N l : ℝ) :
    shift F N l = Drift.avg (2*π) (F.gain l) / (2*N) - Drift.avg (2*π) (Lift.initial N) :=
  rfl

theorem shift_error : ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|≤F.ε →
    ∀ N : ℝ, 2≤N → 8≤N^(39/200:ℝ) →
      |N * shift F N l - l^3 * (F.A.m₀/12)| ≤ C * |l|^5 + Lift.meanCost * N^(-(1/200:ℝ)) := by
  obtain ⟨C,c,b⟩ := F.mean_remainder
  refine ⟨C/2,by positivity,fun l a N n h => ?_⟩
  have p : 0<N := by linarith
  have u : N * shift F N l - l^3 * (F.A.m₀/12) =
      (Drift.avg (2*π) (F.gain l) - l^3/6*F.A.m₀)/2 - N * full (Lift.initial N) := by
    rw [shift,offset,show full (F.gain l) = Drift.avg (2*π) (F.gain l) from rfl]
    field_simp
    ring
  have r : N*N^(-(201/200:ℝ)) = N^(-(1/200:ℝ)) := by
    calc
      _ = N^(1:ℝ)*N^(-(201/200:ℝ)) := by rw [rpow_one]
      _ = _ := by rw [←rpow_add p]; norm_num
  rw [u]
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_of_pos p]
  apply add_le_add
  · linarith only [b l a]
  exact (mul_le_mul_of_nonneg_left (lift_mean n h) p.le).trans_eq (by rw [mul_left_comm,r])

end Background

end

end EvenHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.EvenHeat.Background.gain_size
#print axioms MigrationGeometry.Carrier.EvenHeat.Background.estimates
#print axioms MigrationGeometry.Carrier.EvenHeat.Background.terminal
#print axioms MigrationGeometry.Carrier.EvenHeat.Background.rem_size
#print axioms MigrationGeometry.Carrier.EvenHeat.Background.shift_error
