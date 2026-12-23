import Migration.Carrier.TimeSynthesis.ExactSuperposition

/-! # Temporal weights and the full gain in both high-frequency commutators -/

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
variable {M D η ζ W : ℝ} {p r ℓ : ℕ}

open TimeAlgebra
variable {X Y : ℝ → ℝ} {T Z : ℝ → ℝ → ℂ}
variable {G : ℝ → ℝ → ℂ}

def differential (i : ℕ) (T : ℝ → ℝ → ℂ) (η ζ : ℝ) :=
  ((ζ:ℂ)*Complex.I)^i*T η ζ

theorem differential_norm (T : ℝ → ℝ → ℂ) (i : ℕ) (η ζ : ℝ) :
    ‖differential i T η ζ‖=|ζ| ^ i * ‖T η ζ‖ := by
  rw [differential,norm_mul,norm_pow,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs]

@[simp] theorem differential_zero (T : ℝ → ℝ → ℂ) : differential 0 T=T :=
  funext fun η => funext fun ζ => by simp [differential]

theorem weighted_mix (n : 2≤N) (l : 1≤k) (v : ℓ≤2) (b : 0≤B)
    (d : ∀ η ζ, ‖T η ζ‖ ≤ B*weight ℓ k N η*envelope k N ζ) (ξ : ℝ) :
    ‖mix T ξ‖ ≤ factor k N * B * weight ℓ k N ξ := by
  obtain ⟨x,z⟩ := convolution n l v ξ
  rw [mix,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) normalization_bound).trans
  apply (norm_integral_le_of_norm_le (x.const_mul B)
    (Eventually.of_forall fun η => ?_)).trans
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left z b).trans_eq (by ring)
  exact (d η (ξ-η)).trans_eq (by ring)

theorem derivative_mix (n : 2≤N) (l : 1≤k) (v : ℓ≤2) (b : 0≤B) (c : 1≤C)
    (j : i+k+48≤J)
    (d : ∀ η, Decay J (B*weight ℓ k N η) (C*speed N) (T η)) (ξ : ℝ) :
    ‖mix (differential i T) ξ‖ ≤
      factor k N * (width N ^ i * expense (i+k) C * B) * weight ℓ k N ξ := by
  have p : 1≤N := by linarith
  have x := width_pos p
  have y := expense_pos c (i+k)
  apply weighted_mix n l v (by positivity)
  intro η ζ
  rw [differential_norm]
  have r := (d η).moments (i:=i) (k:=k) (r:=0) p c (by omega) ζ
  rw [pow_zero,one_mul,zero_add,←mul_assoc _ B] at r
  exact r

theorem Family.bound (h : Family J A B (C*speed N) (weight ℓ k N) U T)
    (n : 2≤N) (l : 1≤k) (v : ℓ≤2) (b : 0≤B) (c : 1≤C) (j : k+48≤J) (ξ : ℝ) :
    ‖synthesize U T ξ‖ ≤ (A+factor k N*(expense k C*B))*weight ℓ k N ξ := by
  have d := derivative_mix (i:=0) n l v b c (by omega : 0+k+48≤J) h.decay ξ
  rw [differential_zero,zero_add,pow_zero,one_mul] at d
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.tail ξ) d)

end

/-! ## Weights at input and output compared even for cancellation into zero frequency -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {i j k J : ℕ} {A B C H R S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
variable {M D η ζ W : ℝ} {p r ℓ : ℕ}

open TimeAlgebra
variable {X Y : ℝ → ℝ} {T Z : ℝ → ℝ → ℂ}
variable {G : ℝ → ℝ → ℂ}

theorem penalty_abs (n : 1≤N) (ζ : ℝ) : |ζ|≤penalty N ζ*width N := by
  rw [penalty,add_mul,one_mul,div_mul_cancel₀ _ (width_pos n).ne']
  exact le_add_of_nonneg_left (width_pos n).le

theorem one_shift (n : 1≤N) (h : cutoff N≤|η|) (ζ : ℝ) :
    1+|ζ+η|≤penalty N ζ*(1+|η|) := by
  have e := (width_cut n).trans h
  have k := mul_le_mul_of_nonneg_left (e.trans (le_add_of_nonneg_left
    (show (0:ℝ)≤1 by norm_num))) (div_nonneg (abs_nonneg ζ) (width_pos n).le)
  rw [div_mul_cancel₀ _ (width_pos n).ne'] at k
  unfold penalty
  linarith [abs_add_le ζ η]

theorem scale_shift (n : 1≤N) (ζ η : ℝ) :
    scale N (ζ+η) ≤ penalty N ζ * scale N η := by
  have e := scale_penalty n ζ
  have v : 0<N := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right e (scale_pos _ _).le)
  unfold scale
  have h := div_le_div_of_nonneg_right (abs_add_le ζ η) (sq_nonneg N)
  rw [add_div] at h
  linarith [mul_nonneg (by positivity : 0≤|ζ| / N^2) (by positivity : 0≤|η| / N^2)]

theorem envelope_shift (n : 1≤N) (h : cutoff N≤|η|) (k : ℕ) (ζ : ℝ) :
    envelope k N η ≤ penalty N ζ^(k+1) * envelope k N (ζ+η) := by
  have u := scale_pos N η
  have w := scale_pos N (ζ+η)
  have x := zero_le_one.trans (penalty_ge n ζ)
  rw [envelope,envelope,←mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans (mul_le_mul (one_shift n h ζ)
    (pow_le_pow_left₀ w.le (scale_shift n ζ η) k) (by positivity) (by positivity))
  rw [mul_pow,pow_succ]
  exact le_of_eq (by ring)

theorem mu_shift (n : 1≤N) (h : cutoff N≤|η|) (ζ : ℝ) :
    μ (ζ+η)≤penalty N ζ*μ η := by
  apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans (penalty_ge n ζ)) (μ_pos _).le)
  rw [mul_pow,μ_sq,μ_sq]
  exact (one_shift n h ζ).trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (penalty_ge n ζ) (by decide)) (by positivity))

theorem window_cube (n : 1≤N) : width N^3 ≤ cutoff N^2 := by
  have p := zero_le_one.trans n
  rw [width,cutoff,←rpow_mul_natCast p,←rpow_mul_natCast p]
  exact rpow_le_rpow_of_exponent_le n (by norm_num)

theorem output_floor (n : 1≤N) (h : cutoff N≤|η|) (ζ : ℝ) :
    cutoff N ≤ 8*penalty N ζ^3*(1+|ζ+η|) := by
  have b := penalty_ge n ζ
  have p := cutoff_pos n
  have q := one_le_pow₀ (n:=3) b
  have u : |η|≤|ζ+η|+|ζ| := by simpa only [add_sub_cancel_left] using abs_sub (ζ+η) ζ
  by_cases t : cutoff N≤2*|ζ+η|
  · linarith [mul_le_mul_of_nonneg_right q (show 0≤1+|ζ+η| by positivity)]
  have e : cutoff N ≤ 2*(penalty N ζ*width N) := by linarith [penalty_abs n ζ]
  have j := pow_le_pow_left₀ p.le e 3
  rw [mul_pow,mul_pow] at j
  have k := j.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (window_cube n) (by positivity)) (by positivity))
  have v : cutoff N ≤ 8 * penalty N ζ ^ 3 := by
    apply le_of_mul_le_mul_right _ (pow_pos p 2)
    linarith only [k]
  exact v.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (abs_nonneg _)))

end

/-! ## All inverse powers of the frequency weight on the upper band -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {i j k J : ℕ} {A B C H R S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
variable {M D η ζ W : ℝ} {p r ℓ : ℕ}

open TimeAlgebra
variable {X Y : ℝ → ℝ} {T Z : ℝ → ℝ → ℂ}
variable {G : ℝ → ℝ → ℂ}

def high (N : ℝ) (X : ℝ → ℝ) (η : ℝ) := if cutoff N≤|η| then X η else 0
def negative (ℓ k : ℕ) (N η : ℝ) := envelope k N η/μ η^ℓ
def moveCost (r i : ℕ) (C N : ℝ) := 8*log N * (width N^i*expense (r+i+1) C)

theorem negative_pos (ℓ k : ℕ) (N η : ℝ) : 0<negative ℓ k N η :=
  div_pos (envelope_pos _ _ _) (pow_pos (μ_pos _) _)

theorem negative_shift (n : 1≤N) (h : cutoff N≤|η|) (ℓ k : ℕ) (ζ : ℝ) :
    negative ℓ k N η ≤ penalty N ζ^(k+1+ℓ) * negative ℓ k N (ζ+η) := by
  have p := zero_le_one.trans (penalty_ge n ζ)
  have v := μ_pos η
  have u := μ_pos (ζ+η)
  rw [negative,negative,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_trans (mul_le_mul (envelope_shift n h k ζ)
    (pow_le_pow_left₀ u.le (mu_shift n h ζ) ℓ) (by positivity)
    (mul_nonneg (pow_nonneg p _) (envelope_pos _ _ _).le))
  rw [mul_pow,pow_add]
  exact le_of_eq (by ring)

theorem high_integral (n : 2≤N) (b : 0≤B) (c : 1≤C) (j : r+i+49≤J)
    (y : ∀ ξ, 0≤Y ξ)
    (u : ∀ η ζ, cutoff N≤|η| → X η ≤ penalty N ζ^r * Y (ζ+η))
    (d : ∀ η, Decay J (B*high N X η) (C*speed N) (T η)) (ξ : ℝ) :
    ‖mix (differential i T) ξ‖ ≤ moveCost r i C N * B * Y ξ := by
  have p : 1≤N := by linarith
  let A := width N^i * expense (r+i+1) C
  have a : 0≤A := mul_nonneg (pow_nonneg (width_pos p).le _) (expense_pos c _).le
  have f (η ζ : ℝ) :
      ‖differential i T η ζ‖≤A*B*Y (ζ+η)*envelope 1 N ζ := by
    have l := pow_pos (zero_lt_one.trans_le (penalty_ge p ζ)) r
    have m : high N X η ≤ penalty N ζ^r * Y (ζ+η) := by
      unfold high
      split
      · exact u η ζ ‹_›
      · exact mul_nonneg l.le (y _)
    apply le_of_mul_le_mul_left _ l
    rw [differential_norm]
    apply ((d η).moments (r:=r) (i:=i) (k:=1) p c (by omega) ζ).trans
    change A*(B*high N X η)*_ ≤ _
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m b) a)
      (envelope_pos _ _ _).le).trans_eq
    ring
  rw [mix,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) normalization_bound).trans
  apply (norm_integral_le_of_norm_le
    (((envelope_integrable n le_rfl).comp_sub_left ξ).const_mul (A*B*Y ξ))
    (Eventually.of_forall fun η => ?_)).trans
  · rw [integral_const_mul,integral_sub_left_eq_self]
    have z := y ξ
    apply (mul_le_mul_of_nonneg_left (mass n le_rfl) (by positivity : 0≤A*B*Y ξ)).trans_eq
    unfold moveCost A
    ring
  simpa only [sub_add_cancel] using f η (ξ-η)

theorem high_negative (n : 2≤N) (b : 0≤B) (c : 1≤C) (j : k+1+ℓ+i+49≤J)
    (d : ∀ η, Decay J (B*high N (negative ℓ k N) η) (C*speed N) (T η)) (ξ : ℝ) :
    ‖mix (differential i T) ξ‖ ≤ moveCost (k+1+ℓ) i C N * B * negative ℓ k N ξ :=
  high_integral n b c j (fun ξ => (negative_pos _ _ _ ξ).le)
    (fun η ζ h => negative_shift (by linarith) h ℓ k ζ) d ξ

end

/-! ## The full high-frequency gain for the height and shifted mass discrepancies -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {i j k J : ℕ} {A B C H R S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
variable {M D η ζ W : ℝ} {p r ℓ : ℕ}

open TimeAlgebra
variable {X Y : ℝ → ℝ} {T Z : ℝ → ℝ → ℂ}
variable {G : ℝ → ℝ → ℂ}

theorem high_time (n : 2≤N) (b : 0≤B) (c : 1≤C)
    (j : k+1+ℓ+3+i+49≤J)
    (d : ∀ η, Decay J (B*high N (negative ℓ k N) η) (C*speed N) (T η)) (ξ : ℝ) :
    ‖mix (differential i T) ξ‖ ≤
      moveCost (k+1+ℓ+3) i C N * B * (8*(1+|ξ|)*negative ℓ k N ξ / cutoff N) := by
  have p : 1≤N := by linarith
  have g := cutoff_pos p
  apply high_integral (Y:=fun ξ => 8*(1+|ξ|)*negative ℓ k N ξ / cutoff N)
    n b c j (fun ξ => by have := negative_pos ℓ k N ξ; positivity) _ d
  intro η ζ h
  apply (negative_shift p h ℓ k ζ).trans
  rw [pow_add _ (k+1+ℓ) 3,mul_assoc (penalty _ _ ^ (k+1+ℓ))]
  have r := penalty_ge p ζ
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←mul_div_assoc,le_div_iff₀ g]
  linarith only [mul_le_mul_of_nonneg_right (output_floor p h ζ) (negative_pos ℓ k N (ζ+η)).le]

theorem high_height (n : 2≤N) (b : 0≤B) (c : 1≤C) (j : k+55≤J)
    (d : ∀ η, Decay J (B*high N (negative 1 k N) η) (C*speed N) (T η)) (ξ : ℝ) :
    ‖mix (differential 1 T) ξ‖ ≤ (8*moveCost (k+5) 1 C N*B/cutoff N)*weight 1 k N ξ := by
  apply (high_time (ℓ:=1) (i:=1) n b c (by omega) d ξ).trans_eq
  have v := μ_pos ξ
  have g := cutoff_pos (by linarith : 1≤N)
  rw [negative,weight,←μ_sq,pow_one]
  field_simp

def frequency (ξ : ℝ) := (ξ:ℂ)*Complex.I+1/2

theorem frequency_bound (ξ : ℝ) : 1+|ξ|≤3*‖frequency ξ‖ := by
  have a := Complex.re_le_norm (frequency ξ)
  have d := Complex.abs_im_le_norm (frequency ξ)
  norm_num [frequency] at a d ⊢
  linarith

theorem frequency_ne (ξ : ℝ) : frequency ξ≠0 := by
  have e := frequency_bound ξ
  intro h
  rw [h,norm_zero] at e
  linarith [abs_nonneg ξ]

theorem high_mass (n : 2≤N) (b : 0≤B) (c : 1≤C) (j : k+54≤J)
    (d : ∀ η, Decay J (B*high N (envelope k N) η) (C*speed N) (T η)) (ξ : ℝ) :
    ‖mix (differential 1 T) ξ / frequency ξ‖ ≤
      (24*moveCost (k+4) 1 C N*B/cutoff N)*envelope k N ξ := by
  have e : negative 0 k N = envelope k N := by funext η; simp [negative]
  rw [←e] at d
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (frequency_ne _))]
  apply (high_time (ℓ:=0) (i:=1) n b c (by omega) d ξ).trans
  rw [e,add_zero]
  have p : 1≤N := by linarith
  have a := log_nonneg p
  have v := width_pos p
  have r := cutoff_pos p
  have h := envelope_pos k N ξ
  have z := expense_pos c (k+4+1+1)
  have u : 0≤moveCost (k+4) 1 C N := by unfold moveCost; positivity
  have y := mul_le_mul_of_nonneg_left (frequency_bound ξ)
    (by positivity : 0≤8*moveCost (k+4) 1 C N*B*envelope k N ξ)
  rw [←mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ r.le
  linarith only [y]

end

end TimeSynthesis

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TimeSynthesis.derivative_mix
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Family.bound
#print axioms MigrationGeometry.Carrier.TimeSynthesis.envelope_shift
#print axioms MigrationGeometry.Carrier.TimeSynthesis.mu_shift
#print axioms MigrationGeometry.Carrier.TimeSynthesis.output_floor
#print axioms MigrationGeometry.Carrier.TimeSynthesis.high_integral
#print axioms MigrationGeometry.Carrier.TimeSynthesis.high_negative
#print axioms MigrationGeometry.Carrier.TimeSynthesis.high_height
#print axioms MigrationGeometry.Carrier.TimeSynthesis.high_mass
