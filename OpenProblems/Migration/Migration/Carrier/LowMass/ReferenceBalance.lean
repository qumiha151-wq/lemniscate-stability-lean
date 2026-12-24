import Migration.Carrier.LowMass.SmallRemainders

/-! # An exact conservation law at fixed reference thickness and its moving defects -/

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

structure Band (L : ℝ) (σ : ℂ) (U : ℝ → ℝ → ℂ) : Prop where
  joint : Continuous (Function.uncurry U)
  parity : ∀ η, Parity σ (U η)
  off : ∀ η, L < |η| → ∀ q, U η q=0

namespace Band

theorem envelope (h : Band L σ U) : ∃ X, Integrable X ∧ Profile σ X 1 U := by
  obtain ⟨F,c,e⟩ := section_family h.parity h.joint
  have f : HasCompactSupport F := by
    apply HasCompactSupport.intro (isCompact_Icc (a:=-L) (b:=L))
    intro η r
    have z := h.off η (lt_of_not_ge (fun i => r (abs_le.mp i)))
    ext q
    rw [e,z]
    rfl
  refine ⟨fun η => ‖F η‖,(c.integrable_of_hasCompactSupport f).norm,h.joint,h.parity,?_⟩
  intro η q
  rw [←e,one_mul]
  exact (F η).norm_coe_le_norm q

theorem int (h : Band L σ U) (q : ℝ) : Integrable (fun η => U η q) := by
  obtain ⟨_,i,p⟩ := h.envelope
  exact (profile_trace p i).int q

theorem shift (h : Band L σ U) : Band L σ (fun η q => frequency η*U η q) := by
  refine ⟨(frequency_cont.comp continuous_fst).mul h.joint,fun η => ?_,?_⟩
  · have i := h.parity η
    exact ⟨fun q => congrArg (frequency η*·) (i.per q),
      fun q => by simp only [i.flip q,mul_left_comm]⟩
  intro η a q
  rw [h.off η a q,mul_zero]

theorem conservation (h : Band L σ U) (g : Band L τ V)
    (e : ∀ η q, HasDerivAt (U η) (frequency η*V η q) q) (t q : ℝ) :
    HasDerivAt (invert U t) (invert (fun η q => frequency η*V η q) t q) q ∧
      HasDerivAt (fun s => invert V s q)
        (invert (fun η q => frequency η*V η q) t q - 1/2*invert V t q) t := by
  obtain ⟨_,i,p⟩ := g.shift.envelope
  exact ⟨spatial h.int p i e t q,shifted_deriv (g.int q) (g.shift.int q) t⟩

end Band

theorem low_vanish (n : 1≤N) (r : 2*cutoff N < |η|) (k : ℕ) (u : Source) :
    (lowInputs k N u η).low = 0 := by
  have x : lowerBand k N η=0 := by rw [lowerBand,gate_right n r.le,sub_self,zero_mul]
  have y (i : Port) : component (lowerBand k N) u i η = 0 := by
    cases i <;> simp [component,Port.size,x]
  have a : (lowInputs k N u η).flat=0 := by
    apply Subtype.ext; funext i; cases i <;> simp [lowInputs,encode,y]
  have v : (lowInputs k N u η).ramp=0 := by
    apply Subtype.ext; funext i; cases i <;> simp [lowInputs,encode,y]
  rw [Split.low,a,v,map_zero,zero_add]
  apply Subtype.ext; funext i; simp [dropHeight]

end

/-! ## A fixed mass and current independent of the moving radius -/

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

def anchorI (N : ℝ) (D : ℝ → Split) (η q : ℝ) :=
  let s := reduced (D η) (frequency η) (lower N)
  s.val .current q - fluxError (lower N) (frequency η) s q

def anchorH (N : ℝ) (D : ℝ → Split) (η q : ℝ) :=
  let s := reduced (D η) (frequency η) (lower N)
  wm (lower N) q*s.val .b q - MovingDensity.massError (lower N) s q+(D η).low.val .P q

theorem anchor_eq (m : Thin N w) (D : ℝ → Split) (η : ℝ) :
    anchorI N D η=initialFlux (m.on_line η).bottom (D η) ∧
    anchorH N D η=initialMass (m.on_line η).bottom (D η) := by
  have z := (m.on_line η).bottom
  constructor <;> funext q
  · unfold anchorI initialFlux reduced
    dsimp only
    rw [z.actual_flux z (D η).low_G,add_sub_cancel_right]
  unfold anchorH initialMass reduced
  dsimp only
  rw [z.bare_mass z (D η).low_G,add_sub_cancel_right]

theorem anchor_cont (m : Thin N w) (h : Lines D X) :
    Continuous (Function.uncurry (anchorI N D)) ∧
    Continuous (Function.uncurry (anchorH N D)) := by
  have r : lower N∈Icc (lower N) (upper N) :=
    ⟨le_rfl,rpow_le_rpow_of_exponent_le m.one (by norm_num :
      -(101/100:ℝ)≤ -(77/100:ℝ))⟩
  have a := h.low_state m r
  have g (i : Slot) := eval_state a i
  have e (i : Slot) : Continuous (fun y : ℝ×ℝ =>
      (reduced (D y.1) (frequency y.1) (lower N)).val i 0) :=
    (g i).comp (continuous_fst.prodMk continuous_const)
  have v := eval_data h.low_data .P
  have z := frequency_cont.comp (continuous_fst (X:=ℝ) (Y:=ℝ))
  unfold Function.uncurry anchorI anchorH MovingDensity.massError fluxError MovingDensity.wave tilt wm co si
  dsimp only
  constructor <;> fun_prop

theorem anchor_band (m : Thin N w) (k : ℕ) (u : Source) :
    Band (2*cutoff N) (-1) (anchorI N (lowInputs k N u)) ∧
    Band (2*cutoff N) 1 (anchorH N (lowInputs k N u)) := by
  obtain ⟨c,g⟩ := anchor_cont m (wide_lines m.one k u)
  have j (η : ℝ) := initial_parity (m.on_line η).bottom (lowInputs k N u η)
  have e (η : ℝ) := anchor_eq m (lowInputs k N u) η
  refine ⟨⟨c,fun η => by rw [(e η).1]; exact (j η).1,?_⟩,
    ⟨g,fun η => by rw [(e η).2]; exact (j η).2,?_⟩⟩
  all_goals
    intro η a q
    simp [anchorI,anchorH,fluxError,MovingDensity.massError,tilt,reduced,
      low_vanish m.one a k u]

theorem anchor_conservation (m : Thin N w) (k : ℕ) (u : Source) (t q : ℝ) :
    let F := anchorI N (lowInputs k N u)
    let H := anchorH N (lowInputs k N u)
    let V := invert (fun η q => frequency η*H η q)
    HasDerivAt (invert F t) (V t q) q ∧
      HasDerivAt (fun r => invert H r q) (V t q - 1/2*invert H t q) t := by
  obtain ⟨i,h⟩ := anchor_band m k u
  apply i.conservation h _ t q
  intro η q
  rw [(anchor_eq m _ η).1,(anchor_eq m _ η).2]
  exact initial_deriv _ _ q

end

/-! ## Return the reference balance to physical time at the actual thickness -/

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

def initialI (k : ℕ) (N : ℝ) (u : Source) := invert (anchorI N (lowInputs k N u))
def initialH (k : ℕ) (N : ℝ) (u : Source) := invert (anchorH N (lowInputs k N u))
def initialT (k : ℕ) (N : ℝ) (u : Source) :=
  invert (fun η q => frequency η*anchorH N (lowInputs k N u) η q)

include b in
theorem low_middle (u : Source) (t q : ℝ) :
    wm (d t) q*((ground k N d u t).val .bq q+2*(co q*(ground k N d u t).val .r q)) =
      initialI k N u t q + force (lowerBand k N) d u .J t q+invert (extraFlux k N d l u) t q := by
  have x := lower_window b.one k
  have i := (anchor_band b.thin k u).1.int q
  have h := (size_control b u).2.slice_int (b.time.range t) (b.integral (by decide)) q
  have a := slot_int (ground_int b u t) .bq q
  have e := slot_int (ground_int b u t) .r q
  have y : Integrable (fun η => loadAt (lowInputs k N u) .J η q (d t)) := by
    simp only [lowInputs,load_assemble (b.actual t),assemble]
    exact (x.int b.n b.a u .j₀ q).add ((x.int b.n b.a u .j₁ q).const_mul _)
  rw [←x.realize_force b.n b.a b.actual u .J,←show lowInputs k N u=encode (lowerBand k N) u from rfl,(flux_bound b).2,
    ground_slot b,ground_slot b,initialI,invert,realize,realize,←mul_assoc (2:ℂ),
    ←inverse_scale,←inverse_add a (e.const_mul _),←inverse_scale,
    ←inverse_add i y]
  erw [←inverse_add (i.add y) h]
  apply congrArg (fun f => TimeFourier.inverse f t)
  funext η
  dsimp only [Pi.add_apply]
  rw [(anchor_eq b.thin _ η).1]
  exact ((wide_lines b.one k u).five η).middle ((b.thin.on_line η).params (b.time.range t))
    (b.thin.on_line η).bottom q

include b in
theorem low_mass (u : Source) (t q : ℝ) :
    wm (d t) q*(ground k N d u t).val .b q + force (lowerBand k N) d u .P t q =
      initialH k N u t q + invert (extraMass k N d l u) t q := by
  have x := lower_window b.one k
  have i := (anchor_band b.thin k u).2.int q
  have h := (size_control b u).1.slice_int (b.time.range t) (b.integral (by decide)) q
  have a := slot_int (ground_int b u t) .b q
  have v := wide_lines b.one k u
  have y := v.mass_int (k:=k) (K:=‖u‖) (fun _ => le_rfl) (b.actual t) b.n
    (by have := b.a; omega) q
  rw [←x.realize_force b.n b.a b.actual u .P,←show lowInputs k N u=encode (lowerBand k N) u from rfl,(mass_bound b).2,ground_slot b,initialH,
    invert,realize,realize,←inverse_scale,←inverse_add (a.const_mul _) y,←inverse_add i h]
  apply congrArg (fun f => TimeFourier.inverse f t)
  funext η
  rw [(anchor_eq b.thin _ η).2]
  have j := (v.five η).excess ((b.thin.on_line η).params (b.time.range t))
    (b.thin.on_line η).bottom q 0
  simp only [mul_zero,add_zero] at j
  exact j

end

/-! ## Precise current and its derivative with the moving input restored -/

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

include b in
theorem low_current (u : Source) (t q : ℝ) :
    initialI k N u t q =
      (ground k N d u t).val .current q - invert (extraFlux k N d l u) t q -
        (d t:ℂ)*physical (lowerBand k N) u .j₁ t q := by
  have c := slot_int (ground_int b u t) .current q
  have i := (size_control b u).2.slice_int (b.time.range t) (b.integral (by decide)) q
  have y := (lower_window b.one k).int b.n b.a u .j₁ q
  rw [initialI,invert,ground_slot b,(flux_bound b).2,realize,physical,
    ←inverse_scale,←inverse_sub c i]
  erw [←inverse_sub (c.sub i) (y.const_mul _)]
  apply congrArg (fun f => TimeFourier.inverse f t)
  funext η
  dsimp only [Pi.sub_apply]
  have h := b.thin.on_line η
  let D := lowInputs k N u η
  have a := (h.params (b.time.range t)).actual_flux h.bottom D.low_G q
  rw [(anchor_eq b.thin _ η).1]
  change initialFlux h.bottom D q = (reduced D (frequency η) (d t)).val .current q -
    (fluxError (d t) (frequency η) (reduced D (frequency η) (d t)) q -
    (d t:ℂ)*D.ramp.val .J q) - (d t:ℂ)*D.ramp.val .J q
  unfold initialFlux reduced
  rw [a]
  ring

theorem initial_derivatives (m : Thin N w) (k : ℕ) (u : Source) (t q : ℝ) :
    HasDerivAt (initialI k N u t) (initialT k N u t q) q ∧
    HasDerivAt (fun r => initialH k N u r q) (initialT k N u t q - 1/2*initialH k N u t q) t :=
  anchor_conservation m k u t q

theorem initial_symmetry (m : Thin N w) (k : ℕ) (u : Source) (t : ℝ) :
    Parity (-1) (initialI k N u t) ∧ Parity 1 (initialT k N u t) :=
  ⟨reflect (anchor_band m k u).1.parity t, reflect (anchor_band m k u).2.shift.parity t⟩

end

end LowMass

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LowMass.Band.envelope
#print axioms MigrationGeometry.Carrier.LowMass.Band.conservation
#print axioms MigrationGeometry.Carrier.LowMass.low_vanish
#print axioms MigrationGeometry.Carrier.LowMass.anchor_eq
#print axioms MigrationGeometry.Carrier.LowMass.anchor_cont
#print axioms MigrationGeometry.Carrier.LowMass.anchor_band
#print axioms MigrationGeometry.Carrier.LowMass.anchor_conservation
#print axioms MigrationGeometry.Carrier.LowMass.low_middle
#print axioms MigrationGeometry.Carrier.LowMass.low_mass
#print axioms MigrationGeometry.Carrier.LowMass.low_current
#print axioms MigrationGeometry.Carrier.LowMass.initial_derivatives
#print axioms MigrationGeometry.Carrier.LowMass.initial_symmetry
