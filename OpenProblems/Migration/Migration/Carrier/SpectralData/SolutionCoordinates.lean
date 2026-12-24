import Migration.Carrier.SpectralData.HighOperator

/-! # Eleven output coordinates and their bounds for the full and reduced spatial inverses -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace SpectralData

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ} {D : ℝ → Split}
open BoundedContinuousFunction
variable {χ : ℝ → ℝ}
variable {u v : Source} {i : Port} {Y : ℝ → ℝ}
variable {F H : ℝ → ℝ → ℝ → ℂ} {W f g h : ℝ → ℝ → ℂ}
variable {L S : ℝ} {z : ℂ}
variable {w : ℂ} {op : Split → ℂ → ℝ → State}

inductive Part where
  | height | slope | density | turn | scaled
  | second (lift : Bool)
  | current (lift : Bool)
  | quotient (lift : Bool)
  deriving Fintype, DecidableEq

def Part.sign : Part → ℂ
  | .slope | .current _ => -1
  | _ => 1

def Part.size (k : ℕ) (N : ℝ) : Part → ℝ → ℝ
  | .height => negative 1 k N
  | .turn | .second true | .current true | .quotient true => TimeAlgebra.weight 1 k N
  | _ => envelope k N

theorem Part.env (k : ℕ) (N : ℝ) (i : Part) : Envelope (size k N i) := by
  cases i <;> try (rename_i e; cases e)
  all_goals first | exact base_env k N | exact weighted_env 1 k N | exact negative_env 1 k N

abbrev Solution := (i : Part) → Signal i.sign

def spectral (k : ℕ) (N : ℝ) (x : Solution) (i : Part) :=
  readout (Part.size k N i) (x i)

def value (k : ℕ) (N : ℝ) (x : Solution) (i : Part) (t q : ℝ) :=
  TimeFourier.inverse (fun ξ => spectral k N x i ξ q) t

theorem output_profile (k : ℕ) (N : ℝ) (x : Solution) (i : Part) :
    Profile i.sign (Part.size k N i) ‖x‖ (spectral k N x i) :=
  (readout_profile (x i) (Part.env _ _ _)).mono (Part.env _ _ _) (norm_le_pi_norm x i)

theorem spectral_inj (k : ℕ) (N : ℝ) : Function.Injective (spectral k N) := by
  intro x y h
  funext i
  exact readout_inj (Part.env _ _ i) (congrFun h i)

theorem pack_solution (W : Part → ℝ → ℝ → ℂ)
    (b : ∀ i, Profile i.sign (Part.size k N i) K (W i)) :
    ∃ x : Solution, ‖x‖≤K ∧ spectral k N x = W := by
  choose x a r using fun i => (b i).pack (Part.env _ _ _)
  have p := (norm_nonneg _).trans (a .height)
  exact ⟨x,(pi_norm_le_iff_of_nonneg p).mpr a,funext r⟩

structure Records (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (x : Solution) (s : ℝ → State) : Prop where
  height : ∀ t q, value k N x .height t q=(s t).val .y q
  slope : ∀ t q, value k N x .slope t q=(s t).val .z q
  density : ∀ t q, value k N x .density t q=(R (d t) q:ℂ)*(s t).val .b q
  turn : ∀ t q, value k N x .turn t q=(s t).val .b 0
  scaled : ∀ t q, value k N x .scaled t q=(d t:ℂ)*(s t).val .b 0
  second : ∀ t q, (R (d t) q:ℂ)⁻¹*value k N x (.second false) t q+
    value k N x (.second true) t q=(s t).val .zq q
  current : ∀ t q, value k N x (.current false) t q+
    (R (d t) q:ℂ)*value k N x (.current true) t q=(s t).val .current q
  quotient : ∀ t q, value k N x (.quotient false) t q+
    (R (d t) q:ℂ)*value k N x (.quotient true) t q=(R (d t) q:ℂ)^2*(s t).val .r q

end

/-! ## Explicit normalized observations and their reflection signs -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ} {D : ℝ → Split}
open BoundedContinuousFunction
variable {χ : ℝ → ℝ}
variable {u v : Source} {i : Port} {Y : ℝ → ℝ}
variable {F H : ℝ → ℝ → ℝ → ℂ} {W f g h : ℝ → ℝ → ℂ}
variable {L S : ℝ} {z : ℂ}
variable {w : ℂ} {op : Split → ℂ → ℝ → State}
variable {x y : Solution} {s : ℝ → State}

def liftField (b : Bool) (η : ℝ) (v : ℂ) := if b then (μ η:ℂ)*v else v

def inspect (η q δ : ℝ) (s : State) : Part → ℂ
  | .height => s.val .y q
  | .slope => s.val .z q
  | .density => observe (μ η) q δ s .density
  | .turn => s.val .b 0
  | .scaled => observe (μ η) 0 δ s .density
  | .second b => liftField b η (observe (μ η) q δ s .second)
  | .current b => liftField b η (observe (μ η) q δ s .current)
  | .quotient b => liftField b η (observe (μ η) q δ s .quotient)

def partField (op : Split → ℂ → ℝ → State) (D : ℝ → Split) (i : Part) (η q δ : ℝ) :=
  inspect η q δ (op (D η) (frequency η) δ) i

theorem inspect_parity (η δ : ℝ) (s : State) (i : Part) :
    Parity i.sign (fun q => inspect η q δ s i) := by
  have e (j : Slot) := (symmetry_state s j).per
  have p (j : Slot) := (symmetry_state s j).flip
  constructor
  · intro q
    cases i <;> simp only [inspect,observe,W,R,sin_add_two_pi,e _ q]
  intro q
  cases i <;> try (rename_i b; cases b)
  all_goals simp [inspect,observe,Part.sign,W,R,liftField,p _ q,Slot.sign]

theorem inspect_linear (η q δ : ℝ) (s t : State) (z : ℂ) (i : Part) :
    inspect η q δ (z • s+t) i=z*inspect η q δ s i+inspect η q δ t i := by
  cases i <;> try (rename_i b; cases b)
  all_goals simp [inspect,observe,liftField] <;> ring

theorem part_linear (X : ℝ → ℝ) (z : ℂ) (u v : Source) (i : Part) (η q δ : ℝ) :
    partField all (encode X (z • u+v)) i η q δ =
      z*partField all (encode X u) i η q δ + partField all (encode X v) i η q δ := by
  simp only [partField,all_linear,inspect_linear]

theorem part_low_linear (X : ℝ → ℝ) (z : ℂ) (u v : Source) (i : Part) (η q δ : ℝ) :
    partField reduced (encode X (z • u+v)) i η q δ =
      z*partField reduced (encode X u) i η q δ + partField reduced (encode X v) i η q δ := by
  simp only [partField,reduced_linear,inspect_linear]

end

/-! ## Generating both summands from the same normalized observation -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ} {D : ℝ → Split}
open BoundedContinuousFunction
variable {χ : ℝ → ℝ}
variable {u v : Source} {i : Port} {Y : ℝ → ℝ}
variable {F H : ℝ → ℝ → ℝ → ℂ} {W f g h : ℝ → ℝ → ℂ}
variable {L S : ℝ} {z : ℂ}
variable {w : ℂ} {op : Split → ℂ → ℝ → State}
variable {x y : Solution} {s : ℝ → State}

def adjust (X : ℝ → ℝ) : Part → ℝ → ℝ
  | .height => fun η => X η/μ η
  | .turn | .second true | .current true | .quotient true => fun η => X η*μ η
  | _ => X

theorem adjust_size (k : ℕ) (N : ℝ) (i : Part) :
    adjust (envelope k N) i=Part.size k N i := by
  cases i <;> try (rename_i b; cases b)
  all_goals funext η; simp [adjust,Part.size,negative,TimeAlgebra.weight,mul_comm]

theorem shift_lift (a : Slices N A S X G) :
    Slices N A S (fun ξ => X ξ*μ ξ)
      (fun η q δ => (μ η:ℂ)*G η q δ) := by
  refine ⟨fun δ r => (Complex.continuous_ofReal.comp
    (μ_continuous.comp continuous_fst)).mul (a.cont _ r),?_,a.size,a.scale⟩
  intro η q δ r
  apply ((a.bound η q δ r).scale (μ η)).mono _ le_rfl
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (μ_pos η)]
  exact le_of_eq (by ring)

theorem turn_scaled (a : Slices N A S X G) :
    Slices N A S X (fun η _ δ => G η 0 δ) :=
  ⟨fun δ r => (a.cont_at 0 δ r).comp continuous_fst,fun η _ => a.bound η 0,a.size,a.scale⟩

theorem lift_pieces (op : Split → ℂ → ℝ → State)
    (a : ∀ i, Slices N A S X (field op D i))
    (y : Slices N A S (fun η => X η/μ η) (partField op D .height))
    (b : Slices N A S (fun η => X η*μ η) (partField op D .turn)) (i : Part) :
    Slices N A S (adjust X i) (partField op D i) := by
  cases i with
  | height => exact y
  | slope => exact a .slope
  | density => exact a .density
  | turn => exact b
  | scaled => exact turn_scaled (a .density)
  | second x => cases x; exact a .second; exact shift_lift (a .second)
  | current x => cases x; exact a .current; exact shift_lift (a .current)
  | quotient x => cases x; exact a .quotient; exact shift_lift (a .quotient)

end

/-! ## All eleven slice bounds in both branches, including the unscaled turn -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ} {D : ℝ → Split}
open BoundedContinuousFunction
variable {χ : ℝ → ℝ}
variable {u v : Source} {i : Port} {Y : ℝ → ℝ}
variable {F H : ℝ → ℝ → ℝ → ℂ} {W f g h : ℝ → ℝ → ℂ}
variable {L S : ℝ} {z : ℂ}
variable {w : ℂ} {op : Split → ℂ → ℝ → State}
variable {x y : Solution} {s : ℝ → State}

def regular (N : ℝ) (op : Split → ℂ → ℝ → State) (D : ℝ → Split) (X : ℝ → ℝ) :=
  ∀ δ ∈ Icc (lower N) (upper N),
    Continuous (fun η => op (D η) (frequency η) δ) ∧
    ∀ η, Symbol δ (μ η) (fun v => op (D η) (frequency η) (δ*exp v))
      (loss δ*X η) (inverseRate δ)

theorem regular_both (h : Lines D X) (b : Thin N w) : regular N all D X ∧ regular N reduced D X := by
  constructor
  · intro δ e
    refine ⟨h.full_state b e,fun η => ?_⟩
    have a := (b.on_line η).params e
    exact ((h.five η).fits a.pos).symbol a (μ_pos _) (by rw [frequency_axis,μ_sq])
  intro δ e
  exact ⟨h.low_state b e,fun η =>
    (h.five η).low_symbol ((b.on_line η).params e) (μ_pos _) (by rw [frequency_axis,μ_sq])⟩

theorem slot_slices (h : Lines D (fun η => K*X η)) (p : 0≤K) (b : Thin N w)
    (e : regular N op D (fun η => K*X η)) :
    Slices N (ceiling N*K) (budget N) (fun η => X η/μ η) (partField op D .height) ∧
    Slices N (ceiling N*K) (budget N) (fun η => X η*μ η) (partField op D .turn) := by
  have a := mul_nonneg (zero_le_one.trans b.ceilings.1) p
  have z (η δ : ℝ) (r : δ ∈ Icc (lower N) (upper N)) :=
    mul_le_mul_of_nonneg_right (b.loss_le r) (h.five η).pos
  constructor
  · refine ⟨fun δ r => eval_state (e δ r).1 .y,?_,a,b.ceilings.2⟩
    intro η q δ r
    have y := μ_pos η
    apply (((e δ r).2 η).readout (b.params r).pos y .y q (by decide)
      (by decide)).mono _ (by linarith [b.budget_le r])
    rw [amplitude]
    apply (mul_le_mul_of_nonneg_right (z η δ r) (by positivity : 0≤1/μ η)).trans_eq
    ring
  refine ⟨?_,?_,a,b.ceilings.2⟩
  · intro δ r
    have f : Continuous (fun p : ℝ × ℝ => (p.1,(0:ℝ))) :=
      continuous_fst.prodMk continuous_const
    exact (eval_state (e δ r).1 .b).comp f
  intro η q δ r
  have y := μ_pos η
  have d₀ := (b.params r).pos
  have l₀ : 0≤loss δ := zero_le_one.trans (b.params r).loss_ge
  apply (((e δ r).2 η).turn d₀ y).mono _ (by linarith [b.budget_le r])
  apply (div_le_div_of_nonneg_left (mul_nonneg l₀ (h.five η).pos)
    (by positivity : 0<1/μ η) (le_add_of_nonneg_right d₀.le)).trans
  rw [one_div,div_inv_eq_mul]
  exact (mul_le_mul_of_nonneg_right (z η δ r) y.le).trans_eq (by ring)

theorem split_slices (h : Lines D (fun η => K*X η)) (p : 0≤K) (b : Thin N w) (i : Part) :
    Slices N (ceiling N*K) (budget N) (adjust X i) (partField all D i) ∧
    Slices N (ceiling N*K) (budget N) (adjust X i) (partField reduced D i) := by
  obtain ⟨m,n⟩ := regular_both h b
  obtain ⟨s,t⟩ := slot_slices h p b m
  obtain ⟨u,v⟩ := slot_slices h p b n
  exact ⟨lift_pieces _ (fun i => (h.slices p b i).1) s t i,
    lift_pieces _ (fun i => (h.slices p b i).2) u v i⟩

end

end SpectralData

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SpectralData.Part.env
#print axioms MigrationGeometry.Carrier.SpectralData.output_profile
#print axioms MigrationGeometry.Carrier.SpectralData.pack_solution
#print axioms MigrationGeometry.Carrier.SpectralData.spectral_inj
#print axioms MigrationGeometry.Carrier.SpectralData.inspect_parity
#print axioms MigrationGeometry.Carrier.SpectralData.inspect_linear
#print axioms MigrationGeometry.Carrier.SpectralData.part_linear
#print axioms MigrationGeometry.Carrier.SpectralData.part_low_linear
#print axioms MigrationGeometry.Carrier.SpectralData.adjust_size
#print axioms MigrationGeometry.Carrier.SpectralData.shift_lift
#print axioms MigrationGeometry.Carrier.SpectralData.lift_pieces
#print axioms MigrationGeometry.Carrier.SpectralData.regular_both
#print axioms MigrationGeometry.Carrier.SpectralData.slot_slices
#print axioms MigrationGeometry.Carrier.SpectralData.split_slices
