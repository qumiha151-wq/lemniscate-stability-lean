import Migration.Carrier.LowHeight.HeightEquation
import Migration.Carrier.MovingDensity.LowSymbolBounds

/-! # Uniform analytic control of the low mass and flux remainders -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LowMass

section
open LowHeight
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
variable (b : Setting k J N B c d l)
variable {j : SpectralData.Part}
variable {x : ℝ} {s : State} {L : ℝ}

def excess (D : ℝ → Split) (η q δ : ℝ) :=
  excessMass δ (reduced (D η) (frequency η) δ) (D η) q

def defect (D : ℝ → Split) (η q δ : ℝ) :=
  fluxRemainder δ (frequency η) (reduced (D η) (frequency η) δ) (D η) q

theorem remainders_cont (h : Lines D X) (m : Thin N w)
    (r : δ∈Icc (lower N) (upper N)) :
    Continuous (fun y : ℝ×ℝ => excess D y.1 y.2 δ) ∧
    Continuous (fun y : ℝ×ℝ => defect D y.1 y.2 δ) := by
  have a := h.low_state m r
  have g (i : Slot) := eval_state a i
  have e (i : Slot) : Continuous (fun y : ℝ×ℝ => (reduced (D y.1) (frequency y.1) δ).val i 0) :=
    (g i).comp (continuous_fst.prodMk continuous_const)
  have v (i : Row) := eval_data h.ramp i
  have z := frequency_cont.comp (continuous_fst (X:=ℝ) (Y:=ℝ))
  unfold excess defect excessMass fluxRemainder MovingDensity.massError fluxError MovingDensity.wave tilt co si
  constructor <;> fun_prop

theorem remainders_parity (D : ℝ → Split) (η δ : ℝ) :
    Parity 1 (fun q => excess D η q δ) ∧ Parity (-1) (fun q => defect D η q δ) := by
  have e (i : Slot) := symmetry_state (reduced (D η) (frequency η) δ) i
  have g (i : Row) := symmetry_data (D η).ramp i
  constructor <;> constructor <;> intro q <;>
    simp only [excess,defect,excessMass,fluxRemainder,MovingDensity.massError,fluxError,MovingDensity.wave,
      co,si,cos_add_two_pi,sin_add_two_pi,cos_pi_sub,sin_pi_sub,Complex.ofReal_neg,
      (e _).per q,(g _).per q,(e _).flip q,(g _).flip q,Row.sign,Slot.sign] <;> ring

theorem remainders_linear (X : ℝ → ℝ) (a : ℂ) (u v : Source) (η q δ : ℝ) :
    excess (encode X (a • u+v)) η q δ =
      a*excess (encode X u) η q δ+excess (encode X v) η q δ ∧
    defect (encode X (a • u+v)) η q δ =
      a*defect (encode X u) η q δ+defect (encode X v) η q δ := by
  have e := (encode_linear X a u v η).2.2
  simp only [excess,defect,excessMass,fluxRemainder,MovingDensity.massError,fluxError,tilt,
    reduced_linear,e,Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,
    BoundedContinuousFunction.add_apply,BoundedContinuousFunction.smul_apply,smul_eq_mul]
  constructor <;> ring

end

/-! ## One low frequency moment controls every logarithmic derivative -/

section
open LowHeight
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
variable (b : Setting k J N B c d l)
variable {j : SpectralData.Part}
variable {x : ℝ} {s : State} {L : ℝ}

def massSize (N : ℝ) := 15*ceiling N*upper N
def fluxSize (N : ℝ) := 36*ceiling N*(cutoff N*upper N)

theorem positive_sizes (m : Thin N w) : 0≤massSize N ∧ 0≤fluxSize N := by
  have c := zero_le_one.trans m.ceilings.1
  have a : 0<upper N := Real.rpow_pos_of_pos (zero_lt_one.trans_le m.one) _
  have z := cutoff_pos m.one
  unfold massSize fluxSize
  constructor <;> positivity

theorem low_moment (n : 1≤N) (k : ℕ) (η : ℝ) :
    μ η ^ 2 * low N (envelope k N) η ≤ 9*cutoff N*slow 0 k N η := by
  have i := (width_ge n).trans (width_cut n)
  have h := narrow n k η
  have p := slow_pos n 0 k η
  unfold low at h ⊢
  split
  next b =>
    rw [if_pos b] at h
    rw [μ_sq]
    exact (mul_le_mul (show 1+|η|≤3*cutoff N by linarith) h
      (envelope_pos k N η).le (by positivity)).trans_eq (by ring)
  rw [mul_zero]
  positivity

theorem small_slices (m : Thin N w) (h : Lines D (fun η => K*low N (envelope k N) η))
    (p : 0≤K) :
    Slices N (massSize N*K) (budget N) (slow 0 k N) (excess D) ∧
    Slices N (fluxSize N*K) (budget N) (slow 0 k N) (defect D) := by
  have v := positive_sizes m
  have e (η q δ : ℝ) (r : δ∈Icc (lower N) (upper N)) :=
    (h.five η).low_errors ((m.on_line η).params r) (μ_pos η) (by rw [μ_sq,frequency_axis]) q
  have f (δ : ℝ) (r : δ∈Icc (lower N) (upper N)) :
      δ*MovingDensity.loss δ≤upper N*ceiling N :=
    mul_le_mul r.2 (m.loss_le r) (zero_le_one.trans (m.params r).loss_ge)
      ((m.params r).pos.le.trans r.2)
  refine ⟨⟨fun _ r => (remainders_cont h m r).1,?_,mul_nonneg v.1 p,m.ceilings.2⟩,
    ⟨fun _ r => (remainders_cont h m r).2,?_,mul_nonneg v.2 p,m.ceilings.2⟩⟩
  · intro η q δ r
    apply (e η q δ r).1.mono _ (by linarith [m.budget_le r])
    have j := mul_le_mul (f δ r) (mul_le_mul_of_nonneg_left (narrow m.one k η) p)
      (h.five η).pos (mul_nonneg ((m.params r).pos.le.trans r.2) (zero_le_one.trans m.ceilings.1))
    unfold massSize
    linarith
  intro η q δ r
  apply (e η q δ r).2.mono _ (by linarith [m.budget_le r])
  have j := mul_le_mul (f δ r) (mul_le_mul_of_nonneg_left (low_moment m.one k η) p)
    (show 0≤K*(μ η^2*low N (envelope k N) η) by
      rw [mul_left_comm]; exact mul_nonneg (sq_nonneg _) (h.five η).pos)
    (mul_nonneg ((m.params r).pos.le.trans r.2) (zero_le_one.trans m.ceilings.1))
  unfold fluxSize
  linarith

end

/-! ## Transport of both small remainders into the actual time equation -/

section
open LowHeight
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity SpectralData
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ a w : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {D : ℝ → Split}
variable {f g y z : ℝ → ℂ}
variable {ζ C H S : ℝ} {T : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ}
variable {Y : ℝ → ℝ}
variable {P Q Z : Source → ℝ → ℝ → ℂ} {M : ℝ → ℝ → ℂ} {τ : ℂ}
variable {u v : Source} {i : Port}
variable (b : Setting k J N B c d l)
variable {j : SpectralData.Part}
variable {x : ℝ} {s : State} {L : ℝ}

def extraMass (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) :=
  send d l (fun u => excess (lowInputs k N u))

def extraFlux (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) :=
  send d l (fun u => defect (lowInputs k N u))

def expenseAt (C : ℝ) (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (N : ℝ) :=
  LowHeight.transfer J k N B c (C*ceiling N) (budget N)

theorem expense_log (a : 0≤C) (p : 0≤B) (J k : ℕ) (c : ℕ → ℝ) :
    LogBound (expenseAt C J k B c) :=
  transfer_log ((LogBound.const a).mul LogBound.height) LogBound.derivatives p J k c

include b in
theorem size_control (u : Source) :
    Slices N (massSize N*‖u‖) (budget N) (slow 0 k N) (excess (lowInputs k N u)) ∧
    Slices N (fluxSize N*‖u‖) (budget N) (slow 0 k N) (defect (lowInputs k N u)) :=
  small_slices b.thin (lower_lines b.one k u) (norm_nonneg u)

include b in
theorem mass_bound :
    Channel 1 (slow 0 k N) (expenseAt 15 J k B c N*upper N) (extraMass k N d l) ∧
      ∀ u, invert (extraMass k N d l u) = realize d (excess (lowInputs k N u)) := by
  have h := pass b (positive_sizes b.thin).1 b.thin.ceilings.2 (by decide : 0≤(2:ℕ))
    (fun u => (size_control b u).1) (fun _ η δ => (remainders_parity _ η δ).1)
    (fun a u v η q δ => (remainders_linear _ a u v η q δ).1)
  rw [massSize,transfer_linear] at h
  exact h

include b in
theorem flux_bound :
    Channel (-1) (slow 0 k N) (expenseAt 36 J k B c N*(cutoff N*upper N)) (extraFlux k N d l) ∧
      ∀ u, invert (extraFlux k N d l u) = realize d (defect (lowInputs k N u)) := by
  have h := pass b (positive_sizes b.thin).2 b.thin.ceilings.2 (by decide : 0≤(2:ℕ))
    (fun u => (size_control b u).2) (fun _ η δ => (remainders_parity _ η δ).2)
    (fun a u v η q δ => (remainders_linear _ a u v η q δ).2)
  rw [fluxSize,transfer_linear] at h
  exact h

theorem small_power (p : 0<N) :
    cutoff N*upper N=N^(-(3/100):ℝ) := by
  rw [cutoff,upper,←Real.rpow_add p]
  norm_num

theorem flux_decay (p : 0≤B) (J k : ℕ) (c : ℕ → ℝ) :
    ∀ᶠ N : ℝ in atTop, expenseAt 36 J k B c N*(cutoff N*upper N) ≤ highSize N := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (expense_log (C:=36) (by norm_num) p J k c).absorb
      (show -(3/100:ℝ)< -(1/100:ℝ) by norm_num)] with N n h
  rw [small_power n]
  exact h

end

end LowMass

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LowMass.remainders_cont
#print axioms MigrationGeometry.Carrier.LowMass.remainders_parity
#print axioms MigrationGeometry.Carrier.LowMass.remainders_linear
#print axioms MigrationGeometry.Carrier.LowMass.low_moment
#print axioms MigrationGeometry.Carrier.LowMass.small_slices
#print axioms MigrationGeometry.Carrier.LowMass.mass_bound
#print axioms MigrationGeometry.Carrier.LowMass.flux_bound
#print axioms MigrationGeometry.Carrier.LowMass.flux_decay
