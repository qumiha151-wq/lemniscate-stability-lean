import Migration.Carrier.MovingSolver.RealRightInverse

/-! # Lifting a mass with bounded shifted time derivative at no inverse-width cost -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace SlowSource

section
open LowHeight LowMass MovingSolver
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
variable {R₀ : (ℝ → ℂ) → ℝ → ℂ}
variable {F G₀ : ℝ → ℝ → ℝ} {H₀ : ℝ → ℝ → ℂ} {Y₀ : ℝ → ℝ → ℝ}
variable {x₀ y₀ : Solution} {s₁ s₂ : ℝ → State}

def rate (k : ℕ) (N : ℝ) (u : Source) := raw (envelope k N) u .p

def mass (k : ℕ) (N : ℝ) (u : Source) (η q : ℝ) := rate k N u η q / frequency η

theorem freq_ne (η : ℝ) : frequency η≠0 := by
  intro h
  have i := frequency_bound η
  rw [h,norm_zero,mul_zero] at i
  linarith [abs_nonneg η]

theorem rate_profile (k : ℕ) (N : ℝ) : Channel 1 (envelope k N) 1 (rate k N) := by
  refine ⟨zero_le_one,fun u => ⟨raw_joint (envelope_cont _ _) u .p,raw_parity _ u .p,?_⟩,?_⟩
  · intro η q
    rw [one_mul,rate,←component_eval]
    exact raw_bound (envelope_pos k N η).le u .p q
  intro a u v η q
  simp only [rate,raw_add,raw_smul]

theorem mass_shift (k : ℕ) (N : ℝ) : tick (mass k N) = rate k N := by
  funext u η q
  exact mul_div_cancel₀ _ (freq_ne η)

theorem mass_profile (n : 1≤N) (k : ℕ) : Channel 1 (slow 0 k N) 3 (mass k N) := by
  have h := rate_profile k N
  refine ⟨by norm_num,fun u => ⟨?_,?_,?_⟩,?_⟩
  · exact (h.profile u).joint.div ((frequency_cont.comp continuous_fst)) (fun x => freq_ne _)
  · intro η
    have i := (h.profile u).parity η
    constructor <;> intro q <;> simp only [mass,i.per q,i.flip q,one_mul]
  · intro η q
    have g := (h.profile u).bound η q
    have j := (width_ge n).trans (width_cut n)
    have z : buffer N η ≤ 3*‖frequency η‖ :=
      (add_le_add_right (div_le_self (abs_nonneg η) j) 1).trans (frequency_bound η)
    rw [mass,norm_div,div_le_iff₀ (norm_pos_iff.mpr (freq_ne η))]
    apply g.trans
    have w := buffer_pos n η
    simp only [slow,TimeAlgebra.weight,pow_zero,one_mul]
    field_simp
    rw [mul_assoc _ 3]
    exact mul_le_mul_of_nonneg_left z (mul_nonneg (norm_nonneg u) (envelope_pos _ _ _).le)
  intro a u v η q
  simp only [mass,h.map a u v η q]
  ring

end

/-! ## The slow mass can be lifted without paying a temporal cutoff factor -/

section
open LowHeight LowMass MovingSolver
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
variable {R₀ : (ℝ → ℂ) → ℝ → ℂ}
variable {F G₀ : ℝ → ℝ → ℝ} {H₀ : ℝ → ℝ → ℂ} {Y₀ : ℝ → ℝ → ℝ}
variable {x₀ y₀ : Solution} {s₁ s₂ : ℝ → State}

theorem commute (h : Spatial σ τ C R₀) (m : Channel σ X K P) :
    act R₀ (tick P) = tick (act R₀ P) := by
  funext u η q
  have i := at_line (m.profile u) η
  have z : Continuous (fun _ : ℝ => (0:ℂ)) := continuous_const
  have a := h.linear z z 1 q
  simp only [one_mul,add_zero] at a
  have e₀ : R₀ (fun _ => 0) q = 0 := by
    linear_combination -a
  have e := h.linear i z (frequency η) q
  simp only [add_zero,e₀] at e
  exact e

def shift (k : ℕ) (N : ℝ) := act constantTerm (mass k N)
def stream (k : ℕ) (N : ℝ) := act LowMass.primitive (rate k N)
def source (k : ℕ) (N : ℝ) := act balanced (rate k N)
def neutral (k : ℕ) (N : ℝ) := act balanced (mass k N)

def freeB (k : ℕ) (N : ℝ) (u : Source) (t : ℝ) := invert (shift k N u) t 0
def freeI (k : ℕ) (N : ℝ) (u : Source) := invert (stream k N u)
def freeT (k : ℕ) (N : ℝ) (u : Source) := invert (source k N u)
def freeH (k : ℕ) (N : ℝ) (u : Source) := invert (neutral k N u)

theorem shift_bound (n : 1≤N) (k : ℕ) :
    Channel 1 (slow 0 k N) 6 (shift k N) := by
  have m := constant_action.lift (mass_profile n k)
  norm_num at m
  exact m

theorem stream_bound (k : ℕ) (N : ℝ) :
    Channel (-1) (envelope k N) 24 (stream k N) := by
  have m := primitive_action.lift (rate_profile k N)
  rw [mul_one] at m
  exact m

theorem source_bound (k : ℕ) (N : ℝ) :
    Channel 1 (envelope k N) 3 (source k N) := by
  have m := balanced_action.lift (rate_profile k N)
  rw [mul_one] at m
  exact m

include b in
theorem free_mass (u : Source) (t q : ℝ) :
    freeH k N u t q = invert (mass k N u) t q + si q^2*freeB k N u t :=
  balanced_value (mass_profile b.one k) (b.integral (by decide)) u t q

include b in
theorem free_balance (u : Source) (t q : ℝ) :
    HasDerivAt (freeI k N u t) (freeT k N u t q) q ∧
      HasDerivAt (fun r => freeH k N u r q)
        (freeT k N u t q-1/2*freeH k N u t q) t := by
  have m := mass_profile b.one k
  have h := correction_pair b m u t q
  dsimp only at h
  rw [←commute primitive_action m,←commute balanced_action m,mass_shift] at h
  exact h

end

/-! ## A constant density and a periodic current lift a slow mass -/

section
open LowHeight LowMass MovingSolver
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
variable {R₀ : (ℝ → ℂ) → ℝ → ℂ}
variable {F G₀ : ℝ → ℝ → ℝ} {H₀ : ℝ → ℝ → ℂ} {Y₀ : ℝ → ℝ → ℝ}
variable {x₀ y₀ : Solution} {s₁ s₂ : ℝ → State}

def freeFields (k : ℕ) (N : ℝ) (u : Source) (t : ℝ) : Slot → ℝ → ℂ
  | .b => fun _ => freeB k N u t
  | .current => freeI k N u t
  | .source => freeT k N u t
  | _ => fun _ => 0

include b in
theorem free_jet (u : Source) (t : ℝ) : Jet (freeFields k N u t) := by
  have h := stream_bound k N
  have i := source_bound k N
  have a := envelope_integrable (k:=k) b.n (by have := b.a; omega)
  refine ⟨?_,?_,?_,fun q => hasDerivAt_const q _,fun q => hasDerivAt_const q _,
    fun q => hasDerivAt_const q _,fun q => (free_balance b u t q).1⟩
  · intro j
    cases j <;> first | exact continuous_const | exact continuous_inverse (h.profile u) a t |
      exact continuous_inverse (i.profile u) a t
  · intro j
    cases j
    all_goals first
      | exact reflect (h.profile u).parity t
      | exact reflect (i.profile u).parity t
      | exact constant_even _
      | exact ⟨fun _ => rfl,fun _ => (mul_zero _).symm⟩
  intro q
  simp [freeFields]

def freeState (b : Setting k J N B c d l) (u : Source) (t : ℝ) : State :=
  (free_jet b u t).realize.choose

theorem free_read (b : Setting k J N B c d l) (u : Source) (t : ℝ) (i : Slot) :
    ⇑((freeState b u t).val i) = freeFields k N u t i :=
  (free_jet b u t).realize.choose_spec i

theorem free_equation (b : Setting k J N B c d l) (u : Source) :
    Equation d (freeState b u) (fun _ _ => 0) (fun t q => -freeI k N u t q)
      (fun t q => invert (mass k N u) t q - (d t:ℂ)^2*co q^2*freeB k N u t) := by
  have e (t q : ℝ) : bare (d t) (freeState b u t) q +
      (invert (mass k N u) t q - (d t:ℂ)^2*co q^2*freeB k N u t) = freeH k N u t q := by
    rw [bare,free_read,free_read,free_mass b,wm_split]
    simp only [freeFields]
    ring
  constructor
  · intro t q
    simp only [fixed_g,free_read,freeFields,mul_zero,add_zero,sub_zero]
    exact hasDerivAt_const t _
  · intro t q
    simp only [free_read,freeFields,mul_zero,add_zero,add_neg_cancel]
  intro t q
  dsimp only
  simp only [e,free_read,freeFields]
  exact (free_balance b u t q).2

end

/-! ## Bound all nonzero lift and compensation coordinates without division by the width -/

section
open LowHeight LowMass MovingSolver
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
variable {R₀ : (ℝ → ℂ) → ℝ → ℂ}
variable {F G₀ : ℝ → ℝ → ℝ} {H₀ : ℝ → ℝ → ℂ} {Y₀ : ℝ → ℝ → ℝ}
variable {x₀ y₀ : Solution} {s₁ s₂ : ℝ → State}

def scaled (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) := thicken d l (shift k N)
def density (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) (η q : ℝ) :=
  pointwise (fun q => ↑|sin q|) (shift k N) u η q + scaled k N d l u η q

def compensation (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) :=
  modulate d l share (pointwise (fun q => co q^2) (scaled k N d l))

def scaledCost (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (N : ℝ) :=
  rateCost 1 J k B c N*6
def otherCost (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (N : ℝ) :=
  rateCost 17 J k B c N*scaledCost J k B c N
def totalCost (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (N : ℝ) :=
  24+scaledCost J k B c N+otherCost J k B c N

theorem total_log (p : 0≤B) (J k : ℕ) (c : ℕ → ℝ) : LogBound (totalCost J k B c) := by
  have h : LogBound (scaledCost J k B c) :=
    (rate_log zero_le_one p J k c).mul (LogBound.const (by norm_num : (0:ℝ)≤6))
  exact ((LogBound.const (by norm_num : (0:ℝ)≤24)).add h).add
    ((rate_log (by norm_num : (0:ℝ)≤17) p J k c).mul h)

include b in
theorem scaled_data :
    Channel 1 (slow 0 k N) (scaledCost J k B c N) (scaled k N d l) ∧
    ∀ u t q, invert (scaled k N d l u) t q=(d t:ℂ)*freeB k N u t := by
  obtain ⟨h,r⟩ := thickness b (shift_bound b.one k)
  exact ⟨drop_upper b.thin h (b.env 0),r⟩

include b in
theorem density_data :
    Channel 1 (slow 0 k N) (6+scaledCost J k B c N) (density k N d l) ∧
    ∀ u t q, invert (density k N d l u) t q=(R (d t) q:ℂ)*freeB k N u t := by
  have h := abs_sine (shift_bound b.one k)
  have i := b.integral (ℓ:=0) (by decide)
  obtain ⟨g,e⟩ := scaled_data b
  refine ⟨h.add g,fun u t q => ?_⟩
  unfold density
  rw [invert_add h g i i,pointwise_value,e,R,Complex.ofReal_add,add_mul]
  rfl

include b in
theorem compensation_data :
    Channel 1 (slow 0 k N) (otherCost J k B c N) (compensation k N d l) ∧
    ∀ u t q, (R (d t) q:ℂ)*invert (compensation k N d l u) t q =
      (d t:ℂ)^2*co q^2*freeB k N u t := by
  obtain ⟨h,e⟩ := multiply b (by decide) (cos_square (scaled_data b).1) (share_bound b.pos) share_even
  refine ⟨h,fun u t q => ?_⟩
  have m : (R (d t) q:ℂ)≠0 := by exact_mod_cast (radius (b.actual t) q).ne'
  unfold compensation
  rw [e,pointwise_value,(scaled_data b).2,←mul_assoc,share,mul_div_cancel₀ _ m]
  ring

include b in
theorem total_price :
    let K := totalCost J k B c N
    0≤K ∧ 6≤K ∧ 24≤K ∧ scaledCost J k B c N ≤ K ∧ 6+scaledCost J k B c N≤K ∧
      otherCost J k B c N≤K := by
  have h := (scaled_data b).1.size
  have e := (compensation_data b).1.size
  dsimp only [totalCost]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

end

end SlowSource

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SlowSource.freq_ne
#print axioms MigrationGeometry.Carrier.SlowSource.rate_profile
#print axioms MigrationGeometry.Carrier.SlowSource.mass_shift
#print axioms MigrationGeometry.Carrier.SlowSource.mass_profile
#print axioms MigrationGeometry.Carrier.SlowSource.commute
#print axioms MigrationGeometry.Carrier.SlowSource.shift_bound
#print axioms MigrationGeometry.Carrier.SlowSource.stream_bound
#print axioms MigrationGeometry.Carrier.SlowSource.source_bound
#print axioms MigrationGeometry.Carrier.SlowSource.free_mass
#print axioms MigrationGeometry.Carrier.SlowSource.free_balance
#print axioms MigrationGeometry.Carrier.SlowSource.free_jet
#print axioms MigrationGeometry.Carrier.SlowSource.free_read
#print axioms MigrationGeometry.Carrier.SlowSource.free_equation
#print axioms MigrationGeometry.Carrier.SlowSource.total_log
#print axioms MigrationGeometry.Carrier.SlowSource.scaled_data
#print axioms MigrationGeometry.Carrier.SlowSource.density_data
#print axioms MigrationGeometry.Carrier.SlowSource.compensation_data
#print axioms MigrationGeometry.Carrier.SlowSource.total_price
