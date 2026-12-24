import Migration.Carrier.LowHeight.LinearMultipliers

/-! # Narrow inputs and exact reconstruction of the reduced moving state -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LowHeight

section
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

def lowInputs (k : ℕ) (N : ℝ) := encode (lowerBand k N)

def feed (k : ℕ) (N : ℝ) (i : Port) (u : Source) := raw (lowerBand k N) u i

theorem slow_succ (k : ℕ) (N η : ℝ) :
    slow 1 k N η = slow 0 k N η * μ η := by
  simp only [slow,TimeAlgebra.weight,pow_one,pow_zero,one_mul]
  ring

theorem low_lines (n : 1≤N) (k : ℕ) (u : Source) :
    Lines (lowInputs k N u) (fun η => 3*‖u‖*slow 0 k N η) :=
  widen_lines (lower_lines n k u) fun η =>
    (mul_le_mul_of_nonneg_left (narrow n k η) (norm_nonneg u)).trans_eq (by ring)

theorem wide_lines (n : 1≤N) (k : ℕ) (u : Source) :
    Lines (lowInputs k N u) (fun η => ‖u‖*envelope k N η) := by
  have e := lower_window n k
  exact widen_lines (encode_lines e.cont e.pos u) fun η =>
    mul_le_mul_of_nonneg_left (e.le η) (norm_nonneg u)

def order : Port → ℕ
  | .g₁ | .j₁ => 1
  | _ => 0

theorem feed_bound (n : 1≤N) (k : ℕ) (i : Port) :
    Channel i.sign (slow (order i) k N) 3 (feed k N i) := by
  have m := lower_window n k
  refine ⟨by norm_num,fun u => ⟨raw_joint m.cont u i,raw_parity _ u i,?_⟩,?_⟩
  · intro η q
    dsimp only [feed]
    rw [←component_eval]
    apply (raw_bound (m.pos η) u i q).trans
    have e := mul_le_mul_of_nonneg_left ((lower_bound n k η).2.trans (narrow n k η))
      (norm_nonneg u)
    have r := mul_le_mul_of_nonneg_right e (μ_pos η).le
    cases i <;> simp only [Port.size,order,slow_succ] <;> linarith
  intro a u v η q
  simp only [feed,raw_add,raw_smul]

end

/-! ## The moving reduced solution retains a full temporal moment -/

section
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

def ground (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (u : Source) :=
  bundle reduced (lowInputs k N u) d

def piece (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (i : SpectralData.Part) :=
  send d l (fun u => partField reduced (lowInputs k N u) i)

def groundCost (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (N : ℝ) :=
  transfer J k N B c (ceiling N*3) (budget N)

include b in
theorem piece_bound (h : adjust (slow 0 k N) j=slow ℓ k N) (e : ℓ≤2) :
    Channel j.sign (slow ℓ k N) (groundCost J k B c N) (piece k N d l j) := by
  have s (u : Source) := (split_slices (low_lines b.one k u)
    (by positivity) b.thin j).2
  have t (u : Source) := s u
  simp only [h,←mul_assoc] at t
  exact (pass b (mul_nonneg (zero_le_one.trans b.thin.ceilings.1)
    (show (0:ℝ)≤3 by norm_num)) b.thin.ceilings.2 e t
    (fun _ _ _ => inspect_parity _ _ _ _) (fun a u v => part_low_linear _ a u v j)).1

theorem adjust_one (k : ℕ) (N : ℝ) :
    (fun η => slow 0 k N η * μ η) = slow 1 k N :=
  funext fun η => (slow_succ k N η).symm

include b in
theorem ground_int (u : Source) (t : ℝ) :
    Integrable (fun η => reduced (lowInputs k N u η) (frequency η) (d t)) :=
  ((wide_lines b.one k u).integrals (K:=‖u‖) (k:=k)
    (fun _ => le_rfl) b.thin (b.time.range t) b.n b.a).2

include b in
theorem piece_int (u : Source) (j : SpectralData.Part) (t q : ℝ) :
    Integrable (fun η => partField reduced (lowInputs k N u) j η q (d t)) :=
  (size_slices (wide_lines b.one k u) (norm_nonneg _) b.thin j).2.slice_int
    (b.time.range t) (part_int b.n b.a j) q

include b in
theorem piece_exact (u : Source) (j : SpectralData.Part) (t q : ℝ) :
    invert (piece k N d l j u) t q = realize d (partField reduced (lowInputs k N u) j) t q := by
  have s := (size_slices (wide_lines b.one k u) (norm_nonneg _) b.thin j).2
  exact (slice_trace s b.n (by have := b.r; omega) b.time (part_one _ _ _)
    (part_int b.n b.a j)).time t q

end

/-! ## Exact identities for the moving reduced coordinates -/

section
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

theorem groundCost_log (p : 0≤B) (J k : ℕ) (c : ℕ → ℝ) :
    LogBound (groundCost J k B c) :=
  transfer_log (LogBound.height.mul (LogBound.const (show (0:ℝ)≤3 by norm_num)))
    LogBound.derivatives p J k c

include b in
theorem ground_slot (u : Source) (i : Slot) (t q : ℝ) :
    (ground k N d u t).val i q =
      TimeFourier.inverse (fun η => (reduced (lowInputs k N u η) (frequency η) (d t)).val i q) t :=
  slot_sum (ground_int b u t) i q t

include b in
theorem ground_data (u : Source) (t q : ℝ) :
    invert (piece k N d l .density u) t q=(R (d t) q:ℂ)*(ground k N d u t).val .b q ∧
    invert (piece k N d l .turn u) t q=(ground k N d u t).val .b 0 ∧
    invert (piece k N d l .scaled u) t q=(d t:ℂ)*(ground k N d u t).val .b 0 ∧
    invert (piece k N d l (.current false) u) t q+
      (R (d t) q:ℂ)*invert (piece k N d l (.current true) u) t q=(ground k N d u t).val .current q ∧
    invert (piece k N d l (.quotient false) u) t q+
      (R (d t) q:ℂ)*invert (piece k N d l (.quotient true) u) t q=
        (R (d t) q:ℂ)^2*(ground k N d u t).val .r q := by
  have y := ground_slot b u
  have e := piece_exact b u
  have a := piece_int b u
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [e,y,←inverse_scale]
    rfl
  · exact (e _ _ _).trans (y .b t 0).symm
  · rw [e,y,←inverse_scale]
    simp only [realize,partField,inspect,observe,R,sin_zero,abs_zero,zero_add]
  · rw [e,e,realize,realize,y,←inverse_scale,
      ←inverse_add (a (.current false) t q) ((a (.current true) t q).const_mul _)]
    exact congrArg (fun f => TimeFourier.inverse f t) (funext fun η => current_split (b.actual t) η q _)
  rw [e,e,realize,realize,y,←inverse_scale,←inverse_scale,
    ←inverse_add (a (.quotient false) t q) ((a (.quotient true) t q).const_mul _)]
  exact congrArg (fun f => TimeFourier.inverse f t) (funext fun η => quotient_split (b.actual t) η q _)

end

end LowHeight

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LowHeight.low_lines
#print axioms MigrationGeometry.Carrier.LowHeight.wide_lines
#print axioms MigrationGeometry.Carrier.LowHeight.feed_bound
#print axioms MigrationGeometry.Carrier.LowHeight.piece_bound
#print axioms MigrationGeometry.Carrier.LowHeight.ground_int
#print axioms MigrationGeometry.Carrier.LowHeight.piece_int
#print axioms MigrationGeometry.Carrier.LowHeight.piece_exact
#print axioms MigrationGeometry.Carrier.LowHeight.groundCost_log
#print axioms MigrationGeometry.Carrier.LowHeight.ground_data
