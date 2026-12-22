import Migration.Carrier.TwoModes.HorizontalCandidate

/-! # The two slow frame products cancel in the physical coefficient spaces -/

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

open Macro MovingFrame PhaseLinear
variable {A B a b σ K : ℝ} {H : Tangent}
  (g : Dilation A B a b σ) (L : PhaseLinear.Source H A B) (G : Solver H.system A B)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (V : Times S)

open LongPeriod
variable {N R : ℤ} {η : ℝ} {M : ℤ → ℝ} {f u : Slot → E} {P : Mat}

def productRow (P : Mat) (f : Slot → E) (i p : Slot) :=
  V.op (g.path (MovingFrame.block A B 0 P i p)) (f p)

def mult (P : Mat) (f : Slot → E) (i : Slot) := ∑' p, productRow g V P f i p

def Envelope (P : Mat) (A B : ℝ) (M : ℤ → ℝ) :=
  ∀ e f n, ‖(P e f).coef A B n‖ ≤ M n

theorem product_le (p : Envelope P A B M) (f : Slot → E) (i r : Slot) :
    ‖productRow g V P f i r‖ ≤ M (i.2-r.2) * ‖f r‖ := by
  apply (V.bound _ _).trans
  rw [g.path_norm,MovingFrame.block,pow_zero,one_smul]
  exact mul_le_mul_of_nonneg_right (p _ _ _) (norm_nonneg _)

theorem band_shift (n : 0 < N) (i p : Slot) :
    bandSize N i ≤ wt (i.2-p.2) * bandSize N p := by
  have t := weight_add N (i.2-p.2) p.2
  rw [sub_add_cancel] at t
  exact t.trans (mul_le_mul_of_nonneg_right (weight_le n _) (weight_pos ..).le)

theorem band_transfer (n : 0 < N) (h : Majorant j M) :
    Transfer (fun i => bandSize N i^j) (fun i => bandSize N i^j)
      (fun p i => M (i.2-p.2)) (2*mom M j) := by
  have s (p : Slot) := slot_column (fun i : Slot =>
    mul_nonneg (pow_pos (band_pos N i) j).le (h.nn (i.2-p.2))) p h (B:=bandSize N p ^ j)
    (fun i => by
      apply (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (band_pos N i).le (band_shift n i p) j) (h.nn _)).trans_eq
      rw [mul_pow,mul_right_comm])
  exact ⟨fun _ _ => h.nn _,fun i => one_le_pow₀ (band_one N i),fun p => (s p).1,
    fun p => (s p).2⟩

end

/-! ## Absolute convergence and subtraction in the physical frame product -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro MovingFrame PhaseLinear
variable {A B a b σ K : ℝ} {H : Tangent}
  (g : Dilation A B a b σ) (L : PhaseLinear.Source H A B) (G : Solver H.system A B)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (V : Times S)

open LongPeriod
variable {N R : ℤ} {η : ℝ} {M : ℤ → ℝ} {f u : Slot → E} {P : Mat}

variable [CompleteSpace E]

theorem product_bound (n : 0 < N) (p : Envelope P A B M) (h : Majorant j M)
    (s : OrderSum (bandSize N) j f) :
    (∀ i, HasSum (productRow g V P f i) (mult g V P f i)) ∧
    OrderSum (bandSize N) j (mult g V P f) ∧
    orderNorm (bandSize N) j (mult g V P f) ≤ 2*mom M j * orderNorm (bandSize N) j f := by
  obtain ⟨v,w⟩ := (band_transfer n h).apply (fun p => norm_nonneg (f p)) s
    (fun p i => productRow g V P f i p) (fun q i => product_le g V p f i q)
  exact ⟨fun i => (v i).hasSum,w⟩

theorem product_sum (n : 0 < N) (P : Mat) (s : OrderSum (bandSize N) j f) :
    (∀ i, HasSum (productRow g V P f i) (mult g V P f i)) ∧
    OrderSum (bandSize N) j (mult g V P f) := by
  obtain ⟨M,e,p⟩ := four_entries P A B j
  obtain ⟨u,v,_⟩ := product_bound g V n p e s
  exact ⟨u,v⟩

theorem product_sub (n : 0 < N) (P : Mat) (s : OrderSum (bandSize N) j f)
    (t : OrderSum (bandSize N) j u) :
    mult g V P (f-u) = mult g V P f - mult g V P u := by
  funext i
  apply HasSum.tsum_eq
  apply (((product_sum g V n P s).1 i).sub ((product_sum g V n P t).1 i)).congr_fun
  intro m
  rw [productRow,Pi.sub_apply,map_sub]
  rfl

omit [CompleteSpace E] [NormedSpace ℂ E] in
theorem summable_order (s : OrderSum (bandSize N) j f) : Summable (fun i => ‖f i‖) := by
  simpa only [OrderSum,pow_zero,one_mul] using
    (order_lower (band_one N) (Nat.zero_le j) s).1

end

/-! ## Multiplication and division by the slow tangent are exact inverses on both data spaces -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro MovingFrame PhaseLinear
variable {A B a b σ K : ℝ} {H : Tangent}
  (g : Dilation A B a b σ) (L : PhaseLinear.Source H A B) (G : Solver H.system A B)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (V : Times S)

open LongPeriod
variable {N R : ℤ} {η : ℝ} {M : ℤ → ℝ} {f u : Slot → E} {P : Mat}

structure Reverse (L : PhaseLinear.Source H A B) where
  cont : ContinuousData A B →L[ℂ] ContinuousData A B
  mass : IntegralData A B →L[ℂ] IntegralData A B
  continuous_term : Term 0 0 0 H.divide.mat (supTimes A B) cont
  integral_term : Term 0 0 0 H.divide.mat (massTimes A B) mass
  undoC : ∀ f, cont (L.cont f) = f
  undoI : ∀ f, mass (L.mass f) = f

theorem reverse_exists (l : A ≤ B) : Nonempty (Reverse L) := by
  obtain ⟨U,u⟩ := term_exists (supTimes A B) H.divide.mat (show 0+0 ≤ 0 by decide)
  obtain ⟨W,w⟩ := term_exists (massTimes A B) H.divide.mat (show 0+0 ≤ 0 by decide)
  have r (f : ContinuousData A B) : U (L.cont f) = f := by
    apply val_ext l (p:=0)
    intro t i x
    have m := (u.readout l (L.cont f) t le_rfl x)
    rw [L.cont_term.readout l f t le_rfl x,H.undo] at m
    exact congrFun m i
  refine ⟨U,W,u,w,r,?_⟩
  intro f
  let J := lift (incl A B)
  have h (x : ContinuousData A B) : W (L.mass (J x)) = J x := by
    rw [show J = lift (incl A B) from rfl,L.agrees,u.inclusion w (lift_spec _),r]
  exact congrFun ((dense_inc (lift_spec (incl A B))).equalizer
    (W.continuous.comp L.mass.continuous) continuous_id (funext h)) f

end

/-! ## Intertwine each physical matrix product with the fixed interval product -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro MovingFrame PhaseLinear
variable {A B a b σ K : ℝ} {H : Tangent}
  (g : Dilation A B a b σ) (L : PhaseLinear.Source H A B) (G : Solver H.system A B)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (V : Times S)

open LongPeriod
variable {N R : ℤ} {η : ℝ} {M : ℤ → ℝ} {f u : Slot → E} {P : Mat}

def coords (f : DataSum E) (i : Slot) := get i f

theorem packed [CompleteSpace E] {f : Slot → E} (s : Summable (fun i => ‖f i‖)) :
    coords (bundle f) = f := funext (bundle_get s)

theorem path_rows {U : ContinuousData A B →L[ℂ] ContinuousData A B}
    (p : Term 0 0 0 P (supTimes A B) U) (f : ContinuousData A B) :
    mult g (supTimes a b) P (coords (lift g.path f)) = coords (lift g.path (U f)) := by
  funext i
  rw [coords,lift_get]
  have e := p.paths f i
  simp only [raw_zero] at e
  apply HasSum.tsum_eq
  apply (g.path.hasSum e).congr_fun
  intro m
  rw [g.pull_mul,productRow,coords,lift_get]
  rfl

theorem integral_rows {W : IntegralData A B →L[ℂ] IntegralData A B}
    (p : Term 0 0 0 P (massTimes A B) W) (f : IntegralData A B) :
    mult g (massTimes a b) P (coords (lift g.mass f)) = coords (lift g.mass (W f)) := by
  funext i
  rw [coords,lift_get]
  have e := p.row f i
  simp only [raw_zero] at e
  apply HasSum.tsum_eq
  apply (g.mass.hasSum e).congr_fun
  intro m
  rw [productRow,coords,lift_get]
  exact (mass_mul g _ _).symm

end

/-! ## Physical tangent products cancel for all absolutely summable inputs -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro MovingFrame PhaseLinear
variable {A B a b σ K : ℝ} {H : Tangent}
  (g : Dilation A B a b σ) (L : PhaseLinear.Source H A B) (G : Solver H.system A B)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (V : Times S)

open LongPeriod
variable {N R : ℤ} {η : ℝ} {M : ℤ → ℝ} {f u : Slot → E} {P : Mat}

def Reciprocal (H : Tangent) :=
  ∀ f : Slot → E, Summable (fun i => ‖f i‖) →
    mult g V H.divide.mat (mult g V H.multiply.mat f) = f

theorem path_cancel (H : Tangent) : Reciprocal g (supTimes a b) H := by
  obtain ⟨L⟩ := source_exists H A B
  obtain ⟨U⟩ := reverse_exists L g.slow_le
  intro f s
  let u := lift g.inv.path (bundle f)
  have h : coords (lift g.path u) = f := by
    unfold u
    rw [lift_inverse _ _ g.path_right,packed s]
  rw [← h,path_rows g L.cont_term,path_rows g U.continuous_term,U.undoC]

theorem mass_cancel (H : Tangent) : Reciprocal g (massTimes a b) H := by
  obtain ⟨L⟩ := source_exists H A B
  obtain ⟨U⟩ := reverse_exists L g.slow_le
  intro f s
  let u := lift g.inv.mass (bundle f)
  have h : coords (lift g.mass u) = f := by
    unfold u
    rw [lift_inverse _ _ g.mass_right,packed s]
  rw [← h,integral_rows g L.mass_term,integral_rows g U.integral_term,U.undoI]

end

end TwoModes

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TwoModes.product_le
#print axioms MigrationGeometry.Carrier.TwoModes.band_transfer
#print axioms MigrationGeometry.Carrier.TwoModes.product_bound
#print axioms MigrationGeometry.Carrier.TwoModes.product_sub
#print axioms MigrationGeometry.Carrier.TwoModes.summable_order
#print axioms MigrationGeometry.Carrier.TwoModes.reverse_exists
#print axioms MigrationGeometry.Carrier.TwoModes.packed
#print axioms MigrationGeometry.Carrier.TwoModes.path_rows
#print axioms MigrationGeometry.Carrier.TwoModes.integral_rows
#print axioms MigrationGeometry.Carrier.TwoModes.path_cancel
#print axioms MigrationGeometry.Carrier.TwoModes.mass_cancel
