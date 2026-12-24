import Migration.Carrier.LowMass.LowErrorMap

/-! # The low solution and error operators on the original five input channels -/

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

def densitySpec (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) (η q : ℝ) :=
  piece k N d l .density u η q + pointwise (fun q => ↑|sin q|) (shiftSpec k N d l) u η q +
    thicken d l (shiftSpec k N d l) u η q

def scaledSpec (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) (η q : ℝ) :=
  piece k N d l .scaled u η q + thicken d l (shiftSpec k N d l) u η q

def turnSpec (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) (η q : ℝ) :=
  piece k N d l .turn u η q + shiftSpec k N d l u η q

theorem upper_one (m : Thin N w) : upper N≤1 := by linarith [m.small]

theorem drop_upper (m : Thin N w) (h : Channel σ X (K*upper N) P) (e : Envelope X) :
    Channel σ X K P := by
  have p : 0<upper N := Real.rpow_pos_of_pos (zero_lt_one.trans_le m.one) _
  exact h.mono e (mul_le_of_le_one_right (nonneg_of_mul_nonneg_left h.size p) (upper_one m))

include b in
theorem shift_profile :
    Channel 1 (slow 0 k N) (shiftCost J k B c N) (shiftSpec k N d l) :=
  drop_upper b.thin (shift_data b) (b.env 0)

include b in
theorem density_profiles :
    let G := groundCost J k B c N
    let A := shiftCost J k B c N
    let F := rateCost 1 J k B c N*A
    Channel 1 (slow 0 k N) (G+A+F) (densitySpec k N d l) ∧
    Channel 1 (slow 0 k N) (G+F) (scaledSpec k N d l) ∧
    Channel 1 (slow 1 k N) (G+A) (turnSpec k N d l) := by
  have h := shift_profile b
  have y := drop_upper b.thin (thickness b h).1 (b.env 0)
  have g := piece_bound b (j:=.density) (ℓ:=0) rfl (by decide)
  have a := piece_bound b (j:=.scaled) (ℓ:=0) rfl (by decide)
  have r := piece_bound b (j:=.turn) (adjust_one k N) (by decide)
  exact ⟨(g.add (abs_sine h)).add y,a.add y,r.add (h.widen (fun η => (slow_chain b.one k η).2))⟩

include b in
theorem density_values (u : Source) (t q : ℝ) :
    invert (densitySpec k N d l u) t q=(R (d t) q:ℂ)*(lowStateAt b u t).val .b q ∧
    invert (scaledSpec k N d l u) t q=(d t:ℂ)*(lowStateAt b u t).val .b 0 ∧
    invert (turnSpec k N d l u) t q=(lowStateAt b u t).val .b 0 := by
  have h := shift_profile b
  obtain ⟨y,v⟩ := thickness b h
  have i := b.integral (ℓ:=0) (by decide)
  have g := piece_bound b (j:=.density) (ℓ:=0) rfl (by decide)
  have a := piece_bound b (j:=.scaled) (ℓ:=0) rfl (by decide)
  have r := piece_bound b (j:=.turn) (adjust_one k N) (by decide)
  obtain ⟨f,j,m,_⟩ := ground_data b u t q
  have e : invert (shiftSpec k N d l u) t q=shiftB k N d l u t := rfl
  simp only [low_read,fields]
  refine ⟨?_,?_,?_⟩
  · unfold densitySpec
    rw [invert_add (g.add (abs_sine h)) y i i,invert_add g (abs_sine h) i i,
      pointwise_value,v,e,f,R,Complex.ofReal_add]
    ring
  · unfold scaledSpec
    rw [invert_add a y i i,v,e,m,mul_add]
  unfold turnSpec
  rw [invert_add r h (b.integral (by decide)) i,j,e]

end

/-! ## Flux reconstruction with the two distinct corrections in their natural weights -/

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

def flatCurrent (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) (η q : ℝ) :=
  piece k N d l (.current false) u η q-errJ k N d l u η q

def rampCurrent (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) (η q : ℝ) :=
  piece k N d l (.current true) u η q-modulate d l share (feed k N .j₁) u η q

theorem invert_sub (h : Channel σ X K P) (g : Channel τ Y A Q) (i : Integrable X)
    (j : Integrable Y) (u : Source) (t q : ℝ) :
    invert (fun η q => P u η q-Q u η q) t q=invert (P u) t q-invert (Q u) t q :=
  inverse_sub ((h.trace i u).int q) ((g.trace j u).int q) t

include b in
theorem current_profiles (m : Small J k B c N) :
    Channel (-1) (envelope k N) (groundCost J k B c N+1) (flatCurrent k N d l) ∧
    Channel (-1) (slow 1 k N) (groundCost J k B c N+rateCost 17 J k B c N*3)
      (rampCurrent k N d l) := by
  have a := broaden b.one (piece_bound b (j:=.current false) (ℓ:=0) rfl (by decide))
  have i := piece_bound b (j:=.current true) (adjust_one k N) (by decide)
  have p : highSize N≤1 := Real.rpow_le_one_of_one_le_of_nonpos b.one (by norm_num)
  have h := (error_current b).1.mono (base_env _ _) (m.1.trans p)
  have g := multiply b (ℓ:=1) (by decide) (feed_bound b.one k .j₁) (share_bound b.pos) share_even
  exact ⟨a.sub h,i.sub g.1⟩

include b in
theorem current_values (u : Source) (t q : ℝ) :
    invert (flatCurrent k N d l u) t q + (R (d t) q:ℂ)*invert (rampCurrent k N d l u) t q =
    (lowStateAt b u t).val .current q := by
  have a := broaden b.one (piece_bound b (j:=.current false) (ℓ:=0) rfl (by decide))
  have i := piece_bound b (j:=.current true) (adjust_one k N) (by decide)
  obtain ⟨h,e⟩ := error_current b
  obtain ⟨g,r⟩ := multiply b (ℓ:=1) (by decide) (feed_bound b.one k .j₁) (share_bound b.pos) share_even
  have j := b.integral (ℓ:=1) (by decide)
  have v := envelope_integrable (k:=k) b.n (by have := b.a; omega)
  have m : (R (d t) q:ℂ)≠0 := by exact_mod_cast (radius (b.actual t) q).ne'
  have z : (R (d t) q:ℂ)*share q (d t)=d t := mul_div_cancel₀ _ m
  have w : invert (feed k N .j₁ u) t q=physical (lowerBand k N) u .j₁ t q := rfl
  unfold flatCurrent rampCurrent
  rw [invert_sub a h v v,invert_sub i g j j,e,r,mul_sub,←mul_assoc,z,w,low_read]
  change _=repairI k N d l u t q
  rw [repairI,low_current b,←(ground_data b u t q).2.2.2.1]
  ring

end

/-! ## All eleven normalized observations of the repaired low solution -/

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

def output (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) :
    SpectralData.Part → ℝ → ℝ → ℂ
  | .height => heightSpec k N d l u
  | .slope => slopeSpec k N d l u
  | .density => densitySpec k N d l u
  | .scaled => scaledSpec k N d l u
  | .turn => turnSpec k N d l u
  | .second false => couple k N d l false u
  | .second true => smoothPart k N d l u
  | .current false => flatCurrent k N d l u
  | .current true => rampCurrent k N d l u
  | .quotient e => piece k N d l (.quotient e) u

theorem low_records (b : Setting k J N B c d l) {x : Solution}
    (e : spectral k N x=output k N d l u) : Records k N d x (lowStateAt b u) := by
  have v (i : SpectralData.Part) (t q : ℝ) :
      SpectralData.value k N x i t q=invert (output k N d l u i) t q := by
    rw [SpectralData.value,e]; rfl
  constructor <;> intro t q <;> simp only [v,output]
  · rw [low_read]; rfl
  · rw [low_read]; rfl
  · exact (density_values b u t q).1
  · exact (density_values b u t q).2.2
  · exact (density_values b u t q).2.1
  · rw [low_read]; exact (smooth_part b).2 u t q
  · exact current_values b u t q
  rw [low_read]; exact (ground_data b u t q).2.2.2.2

def cost (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (N : ℝ) :=
  groundCost J k B c N + shiftCost J k B c N + rateCost 1 J k B c N*shiftCost J k B c N +
    1 + rateCost 17 J k B c N*3 + responseCost J k B c N + coupleCost J k B c N +
    smoothCost J k B c N

theorem cost_log (p : 0≤B) (J k : ℕ) (c : ℕ → ℝ) : LogBound (cost J k B c) := by
  have y := shift_log p J k c
  have i := ((groundCost_log p J k c).add y).add ((rate_log zero_le_one p J k c).mul y)
  have z := (i.add (LogBound.const zero_le_one)).add
    ((rate_log (by norm_num : (0:ℝ)≤17) p J k c).mul (LogBound.const (by norm_num : (0:ℝ)≤3)))
  exact ((z.add (responseCost_log p J k c)).add (coupleCost_log p J k c)).add
    (smoothCost_log p J k c)

theorem broad_one (n : 1≤N) (h : Channel σ (slow 1 k N) K P) :
    Channel σ (TimeAlgebra.weight 1 k N) K P := h.widen (slow_le n _ _)

theorem broad_height (n : 1≤N) (h : Channel σ (fun η => slow 0 k N η/μ η) K P) :
    Channel σ (negative 1 k N) K P := by
  apply h.widen
  intro η
  rw [negative,pow_one]
  exact div_le_div_of_nonneg_right
    (by simpa only [TimeAlgebra.weight,pow_zero,one_mul] using slow_le n 0 k η) (μ_pos η).le

end

/-! ## One polylogarithmic cost suffices for the solution operator -/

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

include b in
theorem upper_cost :
    let C := cost J k B c N
    let G := groundCost J k B c N
    let A := shiftCost J k B c N
    let F := rateCost 1 J k B c N*A
    0≤C ∧ responseCost J k B c N≤C ∧ G+A+F≤C ∧ G+F≤C ∧ G+A≤C ∧
    coupleCost J k B c N≤C ∧ smoothCost J k B c N≤C ∧ G+1≤C ∧
    G+rateCost 17 J k B c N*3≤C ∧ G≤C := by
  have a := (piece_bound b (j:=.density) (ℓ:=0) rfl (by decide)).size
  have v := (shift_profile b).size
  have i := (LowHeight.response b).1.size
  have j := (coupling b false).1.size
  have m := (smooth_part b).1.size
  have y : 0≤rateCost 1 J k B c N*shiftCost J k B c N :=
    mul_nonneg (b.cost_pos zero_le_one le_rfl) v
  have s : 0≤rateCost 17 J k B c N :=
    b.cost_pos zero_le_one (by norm_num)
  dsimp only [cost]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [a,v,i,j,m,y,s]

include b in
theorem all_channels (m : Small J k B c N) (i : SpectralData.Part) :
    Channel i.sign (SpectralData.Part.size k N i) (cost J k B c N)
      (fun u => output k N d l u i) := by
  obtain ⟨_,r,g,s,a,z,y,j,f,q⟩ := upper_cost b
  obtain ⟨h,v⟩ := LowHeight.response b
  obtain ⟨w,x,p⟩ := density_profiles b
  obtain ⟨l₀,l₁⟩ := current_profiles b m
  cases i with
  | height => exact (broad_height b.one h).mono (negative_env _ _ _) r
  | slope => exact (broaden b.one v).mono (base_env _ _) r
  | density => exact (broaden b.one w).mono (base_env _ _) g
  | turn => exact (broad_one b.one p).mono (weighted_env _ _ _) a
  | scaled => exact (broaden b.one x).mono (base_env _ _) s
  | second e =>
    cases e
    · exact (broaden b.one (coupling b false).1).mono (base_env _ _) z
    exact (broad_one b.one (smooth_part b).1).mono (weighted_env _ _ _) y
  | current e =>
    cases e
    · exact l₀.mono (base_env _ _) j
    exact (broad_one b.one l₁).mono (weighted_env _ _ _) f
  | quotient e =>
    cases e
    · have z₀ := piece_bound b (j:=.quotient false) (ℓ:=0) rfl (by decide)
      exact (broaden b.one z₀).mono (base_env _ _) q
    have z₁ := piece_bound b (j:=.quotient true) (adjust_one k N) (by decide)
    exact (broad_one b.one z₁).mono (weighted_env _ _ _) q

theorem low_solution (b : Setting k J N B c d l) (h : Small J k B c N) :
    ∃ T : Source →L[ℂ] Solution, ‖T‖≤cost J k B c N ∧
    ∀ u, Records k N d (T u) (lowStateAt b u) := by
  obtain ⟨T,m,g⟩ := build_operator (O:=output k N d l) (upper_cost b).1
    (fun u i => (all_channels b h i).profile u)
    (fun z u v i => (all_channels b h i).map z u v)
  exact ⟨T,m,fun u => low_records b (g u)⟩

end

/-! ## The complete low parametrix in the same two Banach spaces as the high one -/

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

def Lifts (k : ℕ) (N : ℝ) (d X : ℝ → ℝ)
    (T : Source →L[ℂ] Solution) (E : Source →L[ℂ] Source) : Prop :=
  ∀ u : Source, ∃ s : ℝ → State, Records k N d (T u) s ∧
    let L := fun i t q => force X d u i t q+force (envelope k N) d (E u) i t q
    Equation d s (L .G) (L .J) (L .P)

theorem lower_operators (p : 0≤B) (c : ℕ → ℝ) (a : 2≤k) (r : k+55≤J) :
    ∃ C : ℝ, 0<C ∧ ∃ j : ℕ, ∀ᶠ N : ℝ in atTop,
      ∀ {d : ℝ → ℝ} {l : ℝ}, SlowHeat.Parameters.Control J N B c d l →
      ∃ (T : Source →L[ℂ] Solution) (E : Source →L[ℂ] Source),
      ‖T‖≤C*Correction.loss j N ∧ ‖E‖≤highSize N ∧ Lifts k N d (lowerBand k N) T E := by
  obtain ⟨C,e,j,y⟩ := cost_log p J k c
  refine ⟨C,e,j,?_⟩
  filter_upwards [y,small_eventually p J k c,eventually_thin,eventually_ge_atTop 2] with N m s v n
  intro d l i
  have z : Setting k J N B c d l := ⟨n,a,r,v,i⟩
  obtain ⟨T,t,h⟩ := low_solution z s
  obtain ⟨E,w,g⟩ := low_error_operator z s
  exact ⟨T,E,t.trans m.2,w,fun u => ⟨lowStateAt z u,h u,g u⟩⟩

end

end LowMass

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LowMass.density_profiles
#print axioms MigrationGeometry.Carrier.LowMass.density_values
#print axioms MigrationGeometry.Carrier.LowMass.current_profiles
#print axioms MigrationGeometry.Carrier.LowMass.current_values
#print axioms MigrationGeometry.Carrier.LowMass.low_records
#print axioms MigrationGeometry.Carrier.LowMass.cost_log
#print axioms MigrationGeometry.Carrier.LowMass.broad_height
#print axioms MigrationGeometry.Carrier.LowMass.upper_cost
#print axioms MigrationGeometry.Carrier.LowMass.all_channels
#print axioms MigrationGeometry.Carrier.LowMass.low_solution
#print axioms MigrationGeometry.Carrier.LowMass.lower_operators
