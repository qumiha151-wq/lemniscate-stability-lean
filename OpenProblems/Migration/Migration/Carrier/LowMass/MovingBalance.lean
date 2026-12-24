import Migration.Carrier.LowMass.MeanCorrection

/-! # The corrected conservation law with two explicitly decaying source coordinates -/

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
variable {R₀ : (ℝ → ℂ) → ℝ → ℂ}

def pointwise (f : ℝ → ℂ) (P : Source → ℝ → ℝ → ℂ) (u : Source) (η q : ℝ) :=
  f q * P u η q

theorem pointwise_value (f : ℝ → ℂ) (P : Source → ℝ → ℝ → ℂ) (u : Source) (t q : ℝ) :
    invert (pointwise f P u) t q=f q*invert (P u) t q := inverse_scale _ _ _

theorem product_bound (h : Channel σ X K P) (m : Continuous f)
    (r : Parity τ f) (a : ∀ q, ‖f q‖≤1) :
    Channel (τ*σ) X K (pointwise f P) := by
  have g : Spatial σ (τ*σ) 1 (fun y q => f q*y q) := by
    refine ⟨zero_le_one,fun c => m.mul c,?_,?_,?_⟩
    · intro y _ p
      constructor <;> intro q <;> simp only [r.per q,p.per q,r.flip q,p.flip q]
      ring
    · intro x y _ _ z q
      ring
    intro A y _ _ e q
    rw [norm_mul,one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (a q)).trans (e q)
  have j := g.lift h
  rw [one_mul] at j
  exact j

theorem cos_norm (q : ℝ) : ‖co q‖≤1 := by
  simpa only [co,Complex.norm_real,Real.norm_eq_abs] using abs_cos_le_one q

theorem twice_odd (h : Channel (-1) X K P) : Channel 1 X K (pointwise co P) := by
  have c : Parity (-1) co := by constructor <;> intro q <;> simp [co]
  simpa only [neg_mul,one_mul,neg_neg] using product_bound h (by unfold co; fun_prop) c cos_norm

theorem cos_square (h : Channel 1 X K P) : Channel 1 X K (pointwise (fun q => co q^2) P) := by
  have c : Parity 1 (fun q => co q^2) := by constructor <;> intro q <;> simp [co]
  rw [←one_mul (1:ℂ)]
  exact product_bound h (by unfold co; fun_prop) c
    (fun q => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (cos_norm q))

theorem abs_sine (h : Channel 1 X K P) : Channel 1 X K (pointwise (fun q => ↑|sin q|) P) := by
  have c : Parity 1 (fun q => ↑|sin q|) := by constructor <;> intro q <;> simp
  rw [←one_mul (1:ℂ)]
  exact product_bound h (by fun_prop) c
    (fun q => by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_abs] using abs_sin_le_one q)

end

/-! ## The full mass error containing the recovered slope -/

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
variable {R₀ : (ℝ → ℂ) → ℝ → ℂ}

def rateCost (S : ℝ) (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (N : ℝ) :=
  LowHeight.transfer J k N B c 1 S

theorem rate_log (s : 0≤S) (p : 0≤B) (J k : ℕ) (c : ℕ → ℝ) :
    LogBound (rateCost S J k B c) :=
  transfer_log (LogBound.const zero_le_one) (LogBound.const s) p J k c

def thicken (d : ℝ → ℝ) (l : ℝ) := modulate d l (fun _ δ => (δ:ℂ))

include b in
theorem thickness (h : Channel σ (slow 0 k N) K P) :
    Channel σ (slow 0 k N) (rateCost 1 J k B c N*K*upper N) (thicken d l P) ∧
    ∀ u t q, invert (thicken d l P u) t q=(d t:ℂ)*invert (P u) t q := by
  obtain ⟨e,r⟩ := multiply b (by decide) h (thickness_bound b.pos) (fun _ => constant_even _)
  have z := transfer_linear J k N B c 1 1 (upper N)
  rw [one_mul] at z
  rw [z,mul_right_comm] at e
  exact ⟨e,r⟩

def residue (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) (η q : ℝ) :=
  extraMass k N d l u η q + 2*pointwise co (thicken d l (slopeSpec k N d l)) u η q

def residueCost (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (N : ℝ) :=
  expenseAt 15 J k B c N+2*(rateCost 1 J k B c N*responseCost J k B c N)

theorem residue_log (p : 0≤B) (J k : ℕ) (c : ℕ → ℝ) :
    LogBound (residueCost J k B c) :=
  (expense_log (by norm_num : (0:ℝ)≤15) p J k c).add
    ((LogBound.const (by norm_num : (0:ℝ)≤2)).mul
      ((rate_log zero_le_one p J k c).mul (responseCost_log p J k c)))

include b in
theorem residue_data :
    Channel 1 (slow 0 k N) (residueCost J k B c N*upper N) (residue k N d l) ∧
    ∀ u t q, invert (residue k N d l u) t q =
      invert (extraMass k N d l u) t q+2*(d t:ℂ)*co q*gradient k N d l u t q := by
  obtain ⟨y,e⟩ := thickness b (LowHeight.response b).2
  have m := (mass_bound b).1
  have j := (twice_odd y).scale 2
  refine ⟨?_,fun u t q => ?_⟩
  · have z := m.add j
    rw [Complex.norm_ofNat,←mul_assoc (2:ℝ),←add_mul] at z
    exact z
  unfold residue gradient
  rw [invert_add m j (b.integral (by decide)) (b.integral (by decide)),
    invert_scale,pointwise_value,e]
  ring

end

/-! ## An explicit rank one correction and its associated flux -/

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
variable {R₀ : (ℝ → ℂ) → ℝ → ℂ}

def shiftSpec (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) :=
  act constantTerm (residue k N d l)
def changeI (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) :=
  tick (act primitive (residue k N d l))
def changeH (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) :=
  act balanced (residue k N d l)
def shiftB (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) (t : ℝ) :=
  invert (shiftSpec k N d l u) t 0

def repairH (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) (t q : ℝ) :=
  initialH k N u t q + invert (changeH k N d l u) t q
def repairI (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) (t q : ℝ) :=
  initialI k N u t q + invert (changeI k N d l u) t q
def repairT (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) (t q : ℝ) :=
  initialT k N u t q + invert (tick (changeH k N d l) u) t q

include b in
theorem repair_equation (u : Source) (t q : ℝ) :
    HasDerivAt (repairI k N d l u t) (repairT k N d l u t q) q ∧
    HasDerivAt (fun s => repairH k N d l u s q)
      (repairT k N d l u t q - 1/2*repairH k N d l u t q) t := by
  obtain ⟨i,j⟩ := initial_derivatives b.thin k u t q
  obtain ⟨r,s⟩ := correction_pair b (residue_data b).1 u t q
  refine ⟨i.add r,?_⟩
  unfold repairH repairT changeH
  rw [mul_add,add_sub_add_comm]
  exact j.add s

def shiftCost (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (N : ℝ) := 2*residueCost J k B c N
def changeCost (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (N : ℝ) := 24*residueCost J k B c N

theorem shift_log (p : 0≤B) (J k : ℕ) (c : ℕ → ℝ) :
    LogBound (shiftCost J k B c) :=
  (LogBound.const (by norm_num : (0:ℝ)≤2)).mul (residue_log p J k c)

theorem change_log (p : 0≤B) (J k : ℕ) (c : ℕ → ℝ) :
    LogBound (changeCost J k B c) :=
  (LogBound.const (by norm_num : (0:ℝ)≤24)).mul (residue_log p J k c)

include b in
theorem shift_data : Channel 1 (slow 0 k N) (shiftCost J k B c N*upper N) (shiftSpec k N d l) := by
  rw [shiftCost,mul_assoc]
  exact constant_action.lift (residue_data b).1

include b in
theorem current_data : Channel (-1) (envelope k N)
    (changeCost J k B c N*(cutoff N*upper N)) (changeI k N d l) := by
  have h := time_weight b.one (primitive_action.lift (residue_data b).1)
  rw [changeCost,show 24*residueCost J k B c N*(cutoff N*upper N)=
    cutoff N*(24*(residueCost J k B c N*upper N)) by ring]
  exact h

include b in
theorem repair_symmetry (u : Source) (t : ℝ) :
    Parity (-1) (repairI k N d l u t) ∧ Parity 1 (repairT k N d l u t) := by
  obtain ⟨i,j⟩ := initial_symmetry b.thin k u t
  have a := reflect ((current_data b).profile u).parity t
  have r := reflect ((time_weight b.one (balanced_action.lift (residue_data b).1)).profile u).parity t
  refine ⟨⟨i.per.add a.per,?_⟩,⟨j.per.add r.per,?_⟩⟩
  · intro q; unfold repairI; rw [i.flip,a.flip,mul_add]
  intro q; unfold repairT changeH; rw [j.flip,r.flip,mul_add]

end

/-! ## Only two source coordinates are needed for the low defect -/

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
variable {R₀ : (ℝ → ℂ) → ℝ → ℂ}

def errJ (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) (η q : ℝ) :=
  extraFlux k N d l u η q - changeI k N d l u η q

def errP (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) (η q : ℝ) :=
  -modulate d l share (thicken d l (pointwise (fun q => co q^2) (shiftSpec k N d l))) u η q

def costJ (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (N : ℝ) :=
  expenseAt 36 J k B c N + changeCost J k B c N

def costP (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (N : ℝ) :=
  rateCost 17 J k B c N*(rateCost 1 J k B c N*shiftCost J k B c N)

theorem costJ_log (p : 0≤B) (J k : ℕ) (c : ℕ → ℝ) : LogBound (costJ J k B c) :=
  (expense_log (by norm_num : (0:ℝ)≤36) p J k c).add (change_log p J k c)

theorem costP_log (p : 0≤B) (J k : ℕ) (c : ℕ → ℝ) : LogBound (costP J k B c) :=
  (rate_log (by norm_num : (0:ℝ)≤17) p J k c).mul
    ((rate_log zero_le_one p J k c).mul (shift_log p J k c))

theorem broaden (n : 1≤N) (h : Channel σ (slow 0 k N) K P) :
    Channel σ (envelope k N) K P :=
  h.widen fun η => by simpa only [TimeAlgebra.weight,pow_zero,one_mul] using slow_le n 0 k η

include b in
theorem error_current :
    Channel (-1) (envelope k N) (costJ J k B c N*(cutoff N*upper N)) (errJ k N d l) ∧
    ∀ u t q, invert (errJ k N d l u) t q =
      invert (extraFlux k N d l u) t q-invert (changeI k N d l u) t q := by
  have h := broaden b.one (flux_bound b).1
  have i := current_data b
  have a := envelope_integrable (k:=k) b.n (by have := b.a; omega)
  rw [costJ,add_mul]
  exact ⟨h.sub i,fun u t q => inverse_sub ((h.trace a u).int q) ((i.trace a u).int q) t⟩

include b in
theorem error_mass :
    Channel 1 (envelope k N) (costP J k B c N*upper N^2) (errP k N d l) ∧
    ∀ u t q, (R (d t) q:ℂ)*invert (errP k N d l u) t q =
      -((d t:ℂ)^2*co q^2*shiftB k N d l u t) := by
  obtain ⟨j,t⟩ := thickness b (cos_square (shift_data b))
  obtain ⟨g,e⟩ := multiply b (by decide) j (share_bound b.pos) share_even
  refine ⟨?_,fun u s q => ?_⟩
  · unfold costP rateCost
    rw [sq (upper N)]
    simp only [mul_assoc] at g ⊢
    exact broaden b.one g.neg
  have p : (R (d s) q:ℂ)≠0 := by exact_mod_cast (radius (b.actual s) q).ne'
  unfold errP invert
  rw [inverse_negative]
  change (R (d s) q:ℂ) * -invert _ s q=_
  rw [e,t,pointwise_value]
  unfold shiftB shiftSpec
  rw [offset_value _ u s q,share]
  field_simp

end

/-! ## Both physical rows after the constant shift -/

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
variable {R₀ : (ℝ → ℂ) → ℝ → ℂ}

theorem wm_split (δ q : ℝ) : wm δ q = si q^2 + (δ:ℂ)^2*co q^2 := by
  have y : si q^2 + co q^2 = 1 := by
    unfold si co
    exact_mod_cast Real.sin_sq_add_cos_sq q
  unfold wm
  linear_combination -(δ:ℂ)^2*y

include b in
theorem repaired_middle (u : Source) (t q : ℝ) :
    wm (d t) q*((ground k N d u t).val .bq q+2*(co q*(ground k N d u t).val .r q)) =
      repairI k N d l u t q + (force (lowerBand k N) d u .J t q + invert (errJ k N d l u) t q) := by
  rw [low_middle b,repairI,(error_current b).2]
  ring

include b in
theorem repaired_mass (u : Source) (t q : ℝ) :
    wm (d t) q*((ground k N d u t).val .b q+shiftB k N d l u t) +
    2*(d t:ℂ)*co q*gradient k N d l u t q +
    (force (lowerBand k N) d u .P t q+(R (d t) q:ℂ)*invert (errP k N d l u) t q) =
    repairH k N d l u t q := by
  have e : invert (changeH k N d l u) t q =
      invert (residue k N d l u) t q+si q^2*shiftB k N d l u t :=
    balanced_value (residue_data b).1 (b.integral (by decide)) u t q
  rw [(error_mass b).2,repairH,e,(residue_data b).2]
  have h := low_mass b u t q
  linear_combination h + shiftB k N d l u t * wm_split (d t) q

end

end LowMass

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LowMass.product_bound
#print axioms MigrationGeometry.Carrier.LowMass.twice_odd
#print axioms MigrationGeometry.Carrier.LowMass.cos_square
#print axioms MigrationGeometry.Carrier.LowMass.abs_sine
#print axioms MigrationGeometry.Carrier.LowMass.rate_log
#print axioms MigrationGeometry.Carrier.LowMass.thickness
#print axioms MigrationGeometry.Carrier.LowMass.residue_log
#print axioms MigrationGeometry.Carrier.LowMass.residue_data
#print axioms MigrationGeometry.Carrier.LowMass.repair_equation
#print axioms MigrationGeometry.Carrier.LowMass.shift_data
#print axioms MigrationGeometry.Carrier.LowMass.current_data
#print axioms MigrationGeometry.Carrier.LowMass.repair_symmetry
#print axioms MigrationGeometry.Carrier.LowMass.costJ_log
#print axioms MigrationGeometry.Carrier.LowMass.costP_log
#print axioms MigrationGeometry.Carrier.LowMass.error_current
#print axioms MigrationGeometry.Carrier.LowMass.error_mass
#print axioms MigrationGeometry.Carrier.LowMass.wm_split
#print axioms MigrationGeometry.Carrier.LowMass.repaired_middle
#print axioms MigrationGeometry.Carrier.LowMass.repaired_mass
