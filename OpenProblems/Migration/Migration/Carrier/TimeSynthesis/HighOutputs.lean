import Migration.Carrier.TimeSynthesis.FieldSynthesis

/-! # High-frequency synthesis of the true height and the full mass with the applied datum -/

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
open MigrationGeometry.Density

def fullSlot (D : ℝ → Split) (i : Slot) (η q δ : ℝ) :=
  (all (D η) (frequency η) δ).val i q

def totalMass (D : ℝ → Split) (η q δ : ℝ) :=
  wm δ q * fullSlot D .b η q δ + 2*((δ:ℂ)*(co q*fullSlot D .z η q δ)) +
    ((D η).load δ).val .P q

def scaledMass (N : ℝ) (D : ℝ → Split) (η q δ : ℝ) :=
  totalMass D η q δ / (R (upper N) q:ℂ)

theorem Lines.fullSlot_cont (h : Lines D X) (t : Thin N w)
    (r : δ ∈ Icc (lower N) (upper N)) (i : Slot) :
    Continuous (fun p : ℝ × ℝ => fullSlot D i p.1 p.2 δ) :=
  eval_state (h.full_state t r) i

theorem Lines.scaledMass_cont (h : Lines D X) (t : Thin N w)
    (r : δ ∈ Icc (lower N) (upper N)) :
    Continuous (fun p : ℝ × ℝ => scaledMass N D p.1 p.2 δ) := by
  have e : Continuous (wm δ) := by unfold wm si; fun_prop
  have y : Continuous co := by unfold co; fun_prop
  have a := ((e.comp continuous_snd).mul (h.fullSlot_cont t r .b)).add
    ((((y.comp continuous_snd).mul (h.fullSlot_cont t r .z)).const_mul (δ:ℂ)).const_mul 2)
  have m := a.add (eval_data (h.full_data δ) .P)
  apply m.div (Complex.continuous_ofReal.comp ((radius_cont _).comp continuous_snd))
  exact fun _ => Complex.ofReal_ne_zero.mpr (radius_positive ((t.params r).pos.trans_le r.2) _).ne'

theorem localization_mass (N δ η q : ℝ) (D : ℝ → Split) :
    localize (scaledMass N D η q) δ =
      fun t => massField δ (response δ (frequency η) ((D η).curve δ)) ((D η).curve δ) q t /
        (R (upper N) q:ℂ) := by
  funext t
  simp only [massField,movingMass_eq]
  rfl

theorem Lines.mass_slices (h : Lines D (fun η => K*X η)) (p : 0≤K) (t : Thin N w) :
    Slices N (4*(ceiling N*K)) (budget N) X (scaledMass N D) := by
  have g := t.ceilings
  refine ⟨fun _ r => h.scaledMass_cont t r,?_,by have := g.1; positivity,g.2⟩
  intro η q δ r
  rw [localization_mass]
  have a := (t.on_line η).params r
  apply (((h.five η).fits a.pos).mass_fixed a (μ_pos η) (by rw [frequency_axis,μ_sq]) q
    r.2).mono _ (by linarith [t.budget_le r])
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (t.loss_le r) (h.five η).pos) (by norm_num : (0:ℝ)≤4)).trans_eq
  ring

end

/-! ## The unscaled height on the high band with one inverse power of the frequency weight -/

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
open MigrationGeometry.Density

theorem high_div (N η : ℝ) (k : ℕ) :
    high N (negative 1 k N) η = high N (envelope k N) η / μ η := by
  unfold high negative
  split <;> simp

theorem Lines.height_slices (h : Lines D (fun η => K*high N (envelope k N) η))
    (p : 0≤K) (t : Thin N w) :
    Slices N (ceiling N*K) (budget N) (high N (negative 1 k N)) (fullSlot D .y) := by
  have g := t.ceilings
  refine ⟨fun _ r => h.fullSlot_cont t r .y,?_,by have := g.1; positivity,g.2⟩
  intro η q δ r
  have a := (t.on_line η).params r
  have z := μ_pos η
  have f := ((h.five η).fits a.pos).symbol a z (by rw [frequency_axis,μ_sq])
  apply (f.readout a.pos z .y q (by decide) (by decide)).mono _ (by linarith [t.budget_le r])
  rw [amplitude,high_div]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (t.loss_le r) (h.five η).pos)
    (by positivity : 0≤1/μ η)).trans_eq
  ring

theorem high_le (e : 0≤X ξ) : high N X ξ ≤ X ξ := by
  unfold high
  split
  · exact le_rfl
  exact e

theorem high_int (a : Integrable X) (N : ℝ) : Integrable (high N X) := by
  exact a.indicator (measurableSet_le measurable_const continuous_abs.measurable)

theorem negative_le (ℓ k : ℕ) (N η : ℝ) : negative ℓ k N η ≤ envelope k N η := by
  have f : 1≤μ η := by
    apply Real.one_le_sqrt.mpr
    exact le_add_of_nonneg_right (abs_nonneg _)
  exact div_le_self (envelope_pos _ _ _).le (one_le_pow₀ f)

theorem envelope_cont (k : ℕ) (N : ℝ) : Continuous (envelope k N) := by
  unfold envelope
  apply Continuous.div continuous_const
  · unfold scale
    fun_prop
  intro η
  have := scale_pos N η
  positivity

theorem negative_int (n : 2≤N) (a : 1≤k) (ℓ : ℕ) : Integrable (negative ℓ k N) := by
  have m : Continuous (negative ℓ k N) := by
    apply Continuous.div _ (μ_continuous.pow ℓ) (fun η => (pow_pos (μ_pos η) _).ne')
    exact envelope_cont _ _
  apply (envelope_integrable n a).mono' m.aestronglyMeasurable
  refine Eventually.of_forall fun η => ?_
  rw [Real.norm_eq_abs,abs_of_pos (negative_pos _ _ _ _)]
  exact negative_le _ _ _ _

end

/-! ## Preservation of the inverse power after summing all shifts -/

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

def packets (d : ℝ → ℝ) (l : ℝ) (G : ℝ → ℝ → ℝ → ℂ) (q η : ℝ) :=
  shifts d l (G η q)

theorem Slices.packets (h : Slices N A S X G) (n : 1≤N) (r : 2≤J)
    (v : Parameters.Control J N B c d l) (e : ∀ η, X η≤1) (q : ℝ) :
    Family J A (spread J N B c A S) (rate J (cap J c)*speed N)
      X (fun η => G η q l) (packets d l G q) :=
  (from_slices n r v h.scale (fun η => h.bound η q) h.size e (h.cont_at q)).1

theorem high_negative_one (ℓ k : ℕ) (N η : ℝ) : high N (negative ℓ k N) η ≤ 1 :=
  (high_le (negative_pos ℓ k N η).le).trans
    ((negative_le ℓ k N η).trans (envelope_one _ _ _))

theorem high_envelope_one (k : ℕ) (N η : ℝ) : high N (envelope k N) η ≤ 1 :=
  (high_le (envelope_pos k N η).le).trans (envelope_one _ _ _)

def highCost (J k ℓ : ℕ) (N B : ℝ) (c : ℕ → ℝ) (A S : ℝ) :=
  A+moveCost (k+1+ℓ) 0 (rate J (cap J c)) N * spread J N B c A S

theorem Slices.inverse_weight (h : Slices N A S (high N (negative ℓ k N)) G)
    (n : 2≤N) (r : k+ℓ+50≤J) (v : Parameters.Control J N B c d l) (a : 1≤k) :
    Swept d l G (highCost J k ℓ N B c A S) (negative ℓ k N) := by
  have p : 1≤N := by linarith
  have e := high_negative_one ℓ k N
  apply h.combine n (by omega) v e (high_int (negative_int n a ℓ) _)
  intro ξ q
  have b := h.packets p (by omega) v e q
  have y := high_negative (i:=0) n (spread_nonneg p v h.scale h.size)
    (rate_one (cap_one J c) J) (by omega) b.decay ξ
  rw [differential_zero] at y
  rw [highCost,add_mul]
  apply (norm_add_le _ _).trans
  exact add_le_add ((b.tail ξ).trans
    (mul_le_mul_of_nonneg_left (high_le (negative_pos _ _ _ _).le) h.size)) y

theorem Lines.high_sweep (h : Lines D (fun η => K*high N (envelope k N) η))
    (p : 0≤K) (t : Thin N w) (n : 2≤N) (r : k+51≤J)
    (v : Parameters.Control J N B c d l) (a : 1≤k) :
    Swept d l (fullSlot D .y) (highCost J k 1 N B c (ceiling N*K) (budget N))
      (negative 1 k N) ∧
    Swept d l (scaledMass N D) (highCost J k 0 N B c (4*(ceiling N*K)) (budget N))
      (envelope k N) := by
  refine ⟨(h.height_slices p t).inverse_weight n (by omega) v a,?_⟩
  have y := h.mass_slices p t
  have z : envelope k N = negative 0 k N := by funext η; simp [negative]
  rw [z] at y ⊢
  exact y.inverse_weight n (by omega) v a

end

/-! ## The two differentiated kernels of the spatial inverse with their exact gains -/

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

def correction (i : ℕ) (d : ℝ → ℝ) (l : ℝ) (G : ℝ → ℝ → ℝ → ℂ) (ξ q : ℝ) :=
  mix (differential i (packets d l G q)) ξ

def heightCost (J k : ℕ) (N B : ℝ) (c : ℕ → ℝ) (K : ℝ) :=
  8*moveCost (k+5) 1 (rate J (cap J c)) N*
    spread J N B c (ceiling N*K) (budget N)/cutoff N

def massCost (J k : ℕ) (N B : ℝ) (c : ℕ → ℝ) (K : ℝ) :=
  24*moveCost (k+4) 1 (rate J (cap J c)) N*
    spread J N B c (4*(ceiling N*K)) (budget N)/cutoff N

theorem Lines.high_errors (h : Lines D (fun η => K*high N (envelope k N) η))
    (p : 0≤K) (t : Thin N w) (n : 2≤N) (r : k+55≤J)
    (v : Parameters.Control J N B c d l) (ξ q : ℝ) :
    ‖correction 1 d l (fullSlot D .y) ξ q‖ ≤
      heightCost J k N B c K * TimeAlgebra.weight 1 k N ξ ∧
    ‖correction 1 d l (scaledMass N D) ξ q / frequency ξ‖ ≤
      massCost J k N B c K * envelope k N ξ := by
  have a : 1≤N := by linarith
  have m := h.mass_slices p t
  have y := h.height_slices p t
  have b := rate_one (cap_one J c) J
  exact ⟨high_height n (spread_nonneg a v y.scale y.size) b r
    (y.packets a (by omega) v (high_negative_one _ _ _) q).decay ξ,
    high_mass n (spread_nonneg a v m.scale m.size) b (by omega)
    (m.packets a (by omega) v (high_envelope_one _ _) q).decay ξ⟩

end

end TimeSynthesis

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TimeSynthesis.Lines.scaledMass_cont
#print axioms MigrationGeometry.Carrier.TimeSynthesis.localization_mass
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Lines.mass_slices
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Lines.height_slices
#print axioms MigrationGeometry.Carrier.TimeSynthesis.high_int
#print axioms MigrationGeometry.Carrier.TimeSynthesis.negative_int
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Slices.packets
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Slices.inverse_weight
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Lines.high_sweep
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Lines.high_errors
