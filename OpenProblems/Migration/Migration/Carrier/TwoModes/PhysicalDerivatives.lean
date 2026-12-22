import Migration.Carrier.TwoModes.HorizontalChange

/-! # Estimates for all excess derivatives of the normalized displacement -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TwoModes

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro LongPeriod
variable {N R : ℤ} {η : ℝ} {M : ℤ → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : Slot → ℝ} {y : Slot → E} {P : Slot → Slot → E}

variable {r p : ℕ}

def symbolN (N m : ℤ) := (waveNo N m : ℂ) * Complex.I

theorem symbolN_norm (N m : ℤ) : ‖symbolN N m‖ = |waveNo N m| := by
  simp [symbolN]

theorem split_symbol (N m : ℤ) :
    symbolN N m = ((N:ℂ)⁻¹) * diffSymbol m := by
  simp only [symbolN,waveNo,diffSymbol,Complex.ofReal_div,Complex.ofReal_intCast]
  rw [div_eq_mul_inv]
  ring

def jets (N : ℤ) (r : ℕ) (y : Slot → E) (i : Slot) := symbolN N i.2^r • y i

def slowJet (r : ℕ) (y : Slot → E) (i : Slot) := diffSymbol i.2^r • y i

theorem jets_zero (N : ℤ) (y : Slot → E) : jets N 0 y = y := by
  funext i
  rw [jets,pow_zero,one_smul]

theorem jets_add (N : ℤ) (p r : ℕ) (y : Slot → E) :
    jets N (p+r) y = jets N p (jets N r y) := by
  funext i
  rw [jets,jets,jets,pow_add,mul_smul]

theorem slow_jets (h : r ≤ p) (t : OrderSum size p y) :
    OrderSum size 0 (slowJet r y) ∧ orderNorm size 0 (slowJet r y) ≤ orderNorm size p y := by
  have w (i : Slot) : size i ^ 0 * ‖slowJet r y i‖ ≤ size i ^ p * ‖y i‖ := by
    rw [slowJet,pow_zero,one_mul,norm_smul,norm_pow]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (norm_nonneg _) (diff_bound i.2) _).trans
        (pow_le_pow_right₀ (size_one i) h)) (norm_nonneg _)
  have v := t.of_nonneg_of_le (fun _ => mul_nonneg (pow_pos (size_pos _) _).le (norm_nonneg _)) w
  exact ⟨v,v.tsum_le_tsum w t⟩

end

/-! ## Every excess derivative gains the prescribed central width -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro LongPeriod
variable {N R : ℤ} {η : ℝ} {M : ℤ → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : Slot → ℝ} {y : Slot → E} {P : Slot → Slot → E}

variable {r p : ℕ}

theorem cut_gain (s : Scales N R η) (d : j+r ≤ k) (v : OrderSum size 0 y) :
    OrderSum (bandSize N) j (jets N r (cut R k y)) ∧
      orderNorm (bandSize N) j (jets N r (cut R k y)) ≤ η^r * orderNorm size 0 y := by
  have h (i : Slot) : bandSize N i ^ j * ‖jets N r (cut R k y) i‖ ≤
      η^r * (size i ^ 0 * ‖y i‖) := by
    rw [jets,cut,norm_smul,norm_smul,norm_pow,symbolN_norm,Complex.norm_real,
      Real.norm_of_nonneg (taper_pos ..).le,← mul_assoc,← mul_assoc,pow_zero,one_mul]
    exact mul_le_mul_of_nonneg_right (s.derivative d i.2) (norm_nonneg _)
  have a := v.mul_left (η^r)
  have t := a.of_nonneg_of_le (fun _ =>
    mul_nonneg (pow_pos (band_pos _ _) _).le (norm_nonneg _)) h
  exact ⟨t,(t.tsum_le_tsum h a).trans_eq (tsum_mul_left ..)⟩

theorem cut_norm (s : Scales N R η) (d : j ≤ k) (v : OrderSum size 0 y) :
    OrderSum (bandSize N) j (cut R k y) ∧
      orderNorm (bandSize N) j (cut R k y) ≤ orderNorm size 0 y := by
  simpa only [jets_zero,pow_zero,one_mul] using cut_gain s (r:=0) d v

theorem cut_scale (R : ℤ) (k : ℕ) (t : ℂ) (y : Slot → E) :
    cut R k (t • y) = t • cut R k y := by
  funext i
  exact smul_comm _ t (y i)

theorem jets_scale (N : ℤ) (r : ℕ) (t : ℂ) (y : Slot → E) :
    jets N r (t • y) = t • jets N r y := by
  funext i
  exact smul_comm _ t (y i)

end

/-! ## The normalizing clock cancels two powers of the long-period frequency -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro LongPeriod
variable {N R : ℤ} {η : ℝ} {M : ℤ → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : Slot → ℝ} {y : Slot → E} {P : Slot → Slot → E}

variable {r p : ℕ}

open PhaseLinear
variable {σ : ℝ}

def displacement (σ : ℝ) (R : ℤ) (k : ℕ) (y : Slot → E) :=
  (σ:ℂ)⁻¹ • cut R k y

def rate (N : ℤ) := speed (N:ℝ)⁻¹

theorem rate_pos (h : 0 < N) : 0 < rate N := speed_pos (by positivity)

theorem rate_cancel (n : 0 < N) :
    ((N:ℂ)⁻¹)^2 * (rate N:ℂ)⁻¹ = (Modulation.clockFactor:ℂ)⁻¹ := by
  rw [rate,PhaseLinear.speed,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,
    Complex.ofReal_intCast,mul_inv_rev,mul_inv_cancel_left₀
      (pow_ne_zero 2 (inv_ne_zero (Int.cast_ne_zero.mpr n.ne' : (N:ℂ) ≠ 0)))]

theorem paid_jets (n : 0 < N) (d : r+p = 2) (R : ℤ) (k : ℕ) (y : Slot → E) :
    ((N:ℂ)⁻¹)^p • jets N r (displacement (rate N) R k y) =
      (Modulation.clockFactor:ℂ)⁻¹ • cut R k (slowJet r y) := by
  funext i
  simp only [Pi.smul_apply,displacement,jets,slowJet,cut,split_symbol,mul_pow,smul_smul]
  congr 1
  rw [← rate_cancel n,← d,pow_add]
  ring

theorem high_jets (n : 0 < N) (R : ℤ) (k r : ℕ) (y : Slot → E) :
    jets N (r+2) (displacement (rate N) R k y) =
      (Modulation.clockFactor:ℂ)⁻¹ • jets N r (cut R k (slowJet 2 y)) := by
  have z := paid_jets n (p:=0) (r:=2) rfl R k y
  rw [pow_zero,one_smul] at z
  rw [jets_add,z,jets_scale]

end

/-! ## Second through sixth spatial derivatives with one constant -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro LongPeriod
variable {N R : ℤ} {η : ℝ} {M : ℤ → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : Slot → ℝ} {y : Slot → E} {P : Slot → Slot → E}

variable {r p : ℕ}

open PhaseLinear
variable {σ : ℝ}

def loss := Modulation.clockFactor⁻¹

theorem loss_pos : 0 < loss := inv_pos.mpr Modulation.clock_pos

theorem pay {w : Slot → ℝ} {C : ℝ} (s : OrderSum w j y) (t : orderNorm w j y ≤ C) :
    OrderSum w j ((Modulation.clockFactor:ℂ)⁻¹ • y) ∧
    orderNorm w j ((Modulation.clockFactor:ℂ)⁻¹ • y) ≤ loss * C := by
  have q := order_ratio (g:=(Modulation.clockFactor:ℂ)⁻¹ • y) (c:=loss) s
    (fun i => by rw [Pi.smul_apply,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg Modulation.clock_pos.le]; rfl)
  exact ⟨q.1,q.2.trans_le (mul_le_mul_of_nonneg_left t loss_pos.le)⟩

theorem low_cost (s : Scales N R η) (d : j ≤ k) (e : r+p=2) (t : OrderSum size 2 y) :
    OrderSum (bandSize N) j (((N:ℂ)⁻¹)^p • jets N r (displacement (rate N) R k y)) ∧
    orderNorm (bandSize N) j (((N:ℂ)⁻¹)^p • jets N r (displacement (rate N) R k y))
      ≤ loss * orderNorm size 2 y := by
  rw [paid_jets s.period e]
  obtain ⟨u,w⟩ := slow_jets (r:=r) (by omega) t
  obtain ⟨a,b⟩ := cut_norm s d u
  exact pay a (b.trans w)

theorem high_cost (s : Scales N R η) (d : j+r ≤ k) (t : OrderSum size 2 y) :
    OrderSum (bandSize N) j (jets N (r+2) (displacement (rate N) R k y)) ∧
    orderNorm (bandSize N) j (jets N (r+2) (displacement (rate N) R k y))
      ≤ loss * (η^r * orderNorm size 2 y) := by
  rw [high_jets s.period]
  obtain ⟨u,w⟩ := slow_jets le_rfl t
  obtain ⟨a,b⟩ := cut_gain s d u
  exact pay a (b.trans (mul_le_mul_of_nonneg_left w (pow_pos s.positive _).le))

end

/-! ## Motion and trace estimates commute with the spatial frequency taper -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro MovingFrame PhaseLinear
variable {A B a b σ K : ℝ} {H : Tangent}
  (g : Dilation A B a b σ) (L : PhaseLinear.Source H A B) (G : Solver H.system A B)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (V : Times S)

variable {f u : DataSum E} {y : Slot → Paths a b} {z : Slot → E}

open LongPeriod
variable {N R : ℤ} {η : ℝ} {M : ℤ → ℝ}

theorem cut_motion (q : ∀ i, Evolves ((σ:ℂ)⁻¹ • y i) (S.into (z i)))
    (R : ℤ) (k : ℕ) (i : Slot) : Evolves (displacement σ R k y i) (S.into (cut R k z i)) := by
  rw [displacement,← cut_scale,cut,Pi.smul_apply,cut,map_smul]
  exact (q i).smul _

theorem displacement_out (S : Scale a b E) (R : ℤ) (k : ℕ) (σ : ℝ) (y : Slot → Paths a b) :
    S.out ∘ displacement σ R k y = displacement σ R k (S.out ∘ y) := by
  funext i
  simp only [Function.comp_apply,displacement,Pi.smul_apply,cut,map_smul]

theorem point_gain {r : ℕ} (s : Scales N R η) (d : j+r ≤ k)
    (u : OrderSum size 0 (fun i => (σ:ℂ)⁻¹ • y i)) :
    OrderSum (bandSize N) j (jets N r (displacement σ R k y)) ∧
    orderNorm (bandSize N) j (jets N r (displacement σ R k y)) ≤
      η^r * orderNorm size 0 (fun i => (σ:ℂ)⁻¹ • y i) := by
  rw [displacement,← cut_scale]
  exact cut_gain s d u

theorem Solves.time_gain {r : ℕ} (s : Scales N R η) (d : j+r ≤ k)
    (t : Solves g V H f y z K) :
    OrderSum (bandSize N) j (jets N r (cut R k z)) ∧
    orderNorm (bandSize N) j (jets N r (cut R k z)) ≤ η^r * K := by
  obtain ⟨p,h⟩ := cut_gain s d t.velocity
  exact ⟨p,h.trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right
    (norm_nn (fun i => (size_pos i).le) 2 (S.out ∘ y))).trans t.bound)
      (pow_pos s.positive _).le)⟩

end

end TwoModes

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TwoModes.split_symbol
#print axioms MigrationGeometry.Carrier.TwoModes.slow_jets
#print axioms MigrationGeometry.Carrier.TwoModes.cut_gain
#print axioms MigrationGeometry.Carrier.TwoModes.cut_norm
#print axioms MigrationGeometry.Carrier.TwoModes.rate_cancel
#print axioms MigrationGeometry.Carrier.TwoModes.paid_jets
#print axioms MigrationGeometry.Carrier.TwoModes.high_jets
#print axioms MigrationGeometry.Carrier.TwoModes.low_cost
#print axioms MigrationGeometry.Carrier.TwoModes.high_cost
#print axioms MigrationGeometry.Carrier.TwoModes.cut_motion
#print axioms MigrationGeometry.Carrier.TwoModes.displacement_out
#print axioms MigrationGeometry.Carrier.TwoModes.point_gain
#print axioms MigrationGeometry.Carrier.TwoModes.Solves.time_gain
