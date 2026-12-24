import Migration.Carrier.SpectralData.PhysicalData

/-! # The two high-frequency errors as one small element of the original input space -/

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

theorem y_even (D : ℝ → Split) (η δ : ℝ) :
    Parity 1 (fun q => fullSlot D .y η q δ) :=
  symmetry_state _ .y

theorem mass_even (D : ℝ → Split) (N η δ : ℝ) :
    Parity 1 (fun q => scaledMass N D η q δ) := by
  have b := symmetry_state (all (D η) (frequency η) δ) .b
  have z := symmetry_state (all (D η) (frequency η) δ) .z
  have p := symmetry_data ((D η).load δ) .P
  constructor
  · intro q
    simp only [scaledMass,totalMass,fullSlot,wm,R,si,co,b.per q,z.per q,p.per q,
      sin_add_two_pi,cos_add_two_pi]
  intro q
  simp only [scaledMass,totalMass,fullSlot,wm,R,si,co,b.flip q,z.flip q,p.flip q,
    sin_pi_sub,cos_pi_sub,Complex.ofReal_neg,Slot.sign,Row.sign,one_mul,neg_one_mul,neg_mul_neg]

theorem correction_even (a : ∀ η δ, Parity 1 (fun q => G η q δ))
    (d : ℝ → ℝ) (l ξ : ℝ) :
    Parity 1 (correction 1 d l G ξ) := by
  have e (q y : ℝ) (h : ∀ η δ, G η q δ=G η y δ) :
      correction 1 d l G ξ q=correction 1 d l G ξ y := by
    have b : packets d l G q=packets d l G y := by
      funext η
      rw [packets,packets,show G η q=G η y from funext (h η)]
    rw [correction,correction,b]
  constructor
  · exact fun q => e _ _ fun η δ => (a η δ).per q
  intro q
  rw [one_mul]
  exact e _ _ fun η δ => (a η δ).flip q |>.trans (one_mul _)

def massSpectrum (N : ℝ) (D : ℝ → Split) (d : ℝ → ℝ) (l : ℝ) :=
  spectrum d l (TimeSynthesis.massError N D d l)

theorem mass_spectrum_even (D : ℝ → Split) (N : ℝ) (d : ℝ → ℝ) (l ξ : ℝ) :
    Parity 1 (massSpectrum N D d l ξ) := by
  have a (η : ℝ) := correction_even (mass_even D N) d l η
  have e (q y : ℝ) (b : ∀ δ, R δ q=R δ y)
      (h : ∀ η, correction 1 d l (scaledMass N D) η q =
        correction 1 d l (scaledMass N D) η y) :
      massSpectrum N D d l ξ q=massSpectrum N D d l ξ y := by
    have m : (fun η => TimeSynthesis.massError N D d l η q) =
        fun η => TimeSynthesis.massError N D d l η y := by
      funext η δ
      simp only [TimeSynthesis.massError,TimeSynthesis.product,TimeSynthesis.primitive,ratio,h,b]
    rw [massSpectrum,TimeSynthesis.spectrum,TimeSynthesis.spectrum,m]
  constructor
  · intro q
    exact e _ _ (fun δ => by simp [R]) (fun η => (a η).per q)
  intro q
  rw [one_mul]
  exact e _ _ (fun δ => by simp [R]) (fun η => (a η).flip q |>.trans (one_mul _))

end

/-! ## Packing prescribed densities in the original five components, with no norm loss -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ} {D : ℝ → Split}
open BoundedContinuousFunction
variable {χ : ℝ → ℝ}
variable {u v : Source} {i : Port} {Y : ℝ → ℝ}

theorem Envelope.size (h : Envelope X) (i : Port) : Envelope (Port.size X i) := by
  refine ⟨size_cont h.cont i,fun ξ => ?_⟩
  cases i <;> first | exact h.pos ξ | exact mul_pos (h.pos ξ) (μ_pos ξ)

theorem raw_injective (h : Envelope X) : Function.Injective (raw X) := by
  intro u v e
  funext i
  exact readout_inj (h.size i) (congrFun e i)

theorem pack_source (h : Envelope X) (W : Port → ℝ → ℝ → ℂ)
    (b : ∀ i, Profile i.sign (Port.size X i) K (W i)) :
    ∃ u : Source, ‖u‖≤K ∧ raw X u = W := by
  choose u a r using fun i => (b i).pack (h.size i)
  have p := (norm_nonneg _).trans (a .g₀)
  exact ⟨u,(pi_norm_le_iff_of_nonneg p).mpr a,funext r⟩

theorem Profile.zero (a : 0≤K) (p : ∀ ξ, 0≤X ξ) (σ : ℂ) :
    Profile σ X K (fun _ _ => 0) :=
  ⟨continuous_const,fun _ => ⟨fun _ => rfl,fun _ => (mul_zero _).symm⟩,
    fun ξ _ => (norm_zero).trans_le (mul_nonneg a (p ξ))⟩

theorem Profile.neg (h : Profile σ X K U) : Profile σ X K (fun ξ q => -U ξ q) := by
  refine ⟨h.joint.neg,fun ξ => ⟨fun q => congrArg Neg.neg ((h.parity ξ).per q),?_⟩,?_⟩
  · intro q
    simp only [(h.parity ξ).flip q,mul_neg]
  intro ξ q
  rw [norm_neg]
  exact h.bound ξ q

theorem size_one (k : ℕ) (N : ℝ) :
    (fun ξ => envelope k N ξ*μ ξ)=TimeAlgebra.weight 1 k N := by
  funext ξ
  rw [TimeAlgebra.weight,pow_one,mul_comm]

def pair (U V : ℝ → ℝ → ℂ) : Port → ℝ → ℝ → ℂ
  | .g₁ => U
  | .p => fun ξ q => -V ξ q
  | _ => fun _ _ => 0

theorem pack_pair (a : 0≤K) (h : Profile 1 (TimeAlgebra.weight 1 k N) K U)
    (p : Profile 1 (envelope k N) K V) :
    ∃ u : Source, ‖u‖≤K ∧ raw (envelope k N) u = pair U V := by
  apply pack_source (base_env _ _)
  intro i
  cases i
  · exact Profile.zero a (fun _ => (envelope_pos _ _ _).le) _
  · simpa only [Port.sign,Port.size,pair,size_one] using h
  · exact Profile.zero a (fun _ => (envelope_pos _ _ _).le) _
  · exact Profile.zero a (fun ξ => mul_nonneg (envelope_pos _ _ _).le (μ_pos ξ).le) _
  exact p.neg

end

/-! ## The packed frequency pair has the required signs on the three physical rows -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ} {D : ℝ → Split}
open BoundedContinuousFunction
variable {χ : ℝ → ℝ}
variable {u v : Source} {i : Port} {Y : ℝ → ℝ}

theorem inverse_zero (t : ℝ) : TimeFourier.inverse (fun _ => 0) t=0 := by
  simp [TimeFourier.inverse]

theorem inverse_negative (f : ℝ → ℂ) (t : ℝ) :
    TimeFourier.inverse (fun ξ => -f ξ) t = -TimeFourier.inverse f t := by
  simpa only [neg_one_mul] using inverse_scale f (-1) t

theorem force_pair (d : ℝ → ℝ) (h : raw X u = pair U V) :
    force X d u .G = (fun t q => TimeFourier.inverse (fun ξ => U ξ q) t) ∧
    force X d u .J = (fun _ _ => 0) ∧
    force X d u .P = (fun t q => -(R (d t) q:ℂ)*TimeFourier.inverse (fun ξ => V ξ q) t) := by
  refine ⟨?_,?_,?_⟩ <;> funext t q <;>
    simp only [force,assemble,physical,h,pair,inverse_zero,inverse_negative,mul_zero,
      zero_add,neg_mul,mul_neg]

def highInputs (k : ℕ) (N : ℝ) (u : Source) := encode (upperBand k N) u

def errorDensities (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) :=
  let D := highInputs k N u
  pair (correction 1 d l (fullSlot D .y)) (massSpectrum N D d l)

def highState (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (u : Source) :=
  bundle all (highInputs k N u) d

theorem error_rows {w : ℂ} (b : Thin N w) (h : SlowHeat.Parameters.Control J N B c d l)
    (n : 2≤N) (a : 2≤k) (r : k+55≤J)
    (j : raw (envelope k N) v = errorDensities k N d l u) :
    let L := fun i t q => force (upperBand k N) d u i t q+force (envelope k N) d v i t q
    Equation d (highState k N d u) (L .G) (L .J) (L .P) := by
  let D := highInputs k N u
  have m := upper_lines b.one k u
  have z := m.high_equation (norm_nonneg _) b h n a (by omega)
  have i := m.mass_price (norm_nonneg _) b n r h a
  have y := (upper_window b.one k).realize_force n a (log_range h (zero_lt_one.trans_le b.one)).2.2 u
  unfold errorDensities at j
  obtain ⟨g,w,p⟩ := force_pair d j
  have s (t q : ℝ) : TimeFourier.inverse (fun ξ => massSpectrum N D d l ξ q) t =
      realize d (TimeSynthesis.massError N D d l) t q := i.exact_at t q
  dsimp only
  rw [g,w,p]
  simp only [y] at z
  simp only [D] at s
  simp only [s,add_zero,neg_mul,←sub_eq_add_neg]
  exact z

end

/-! ## A small high-frequency error in the very same complete source space -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ} {D : ℝ → Split}
open BoundedContinuousFunction
variable {χ : ℝ → ℝ}
variable {u v : Source} {i : Port} {Y : ℝ → ℝ}

def highSize (N : ℝ) := N^(-(1/100:ℝ))

structure HighError (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u v : Source) : Prop where
  exact : raw (envelope k N) v=errorDensities k N d l u
  small : ‖v‖ ≤ highSize N*‖u‖
  equation :
    let L := fun i t q =>
      force (upperBand k N) d u i t q+force (envelope k N) d v i t q
    Equation d (highState k N d u) (L .G) (L .J) (L .P)

theorem high_error (p : 0≤B) (c : ℕ → ℝ) (a : 2≤k) (r : k+55≤J) :
    ∀ᶠ N : ℝ in atTop, ∀ {d : ℝ → ℝ} {l : ℝ}, SlowHeat.Parameters.Control J N B c d l →
    ∀ u : Source, ∃! v : Source, HighError k N d l u v := by
  filter_upwards [high_small p c a r,eventually_thin,eventually_ge_atTop 2] with N e b n
  intro d l h u
  have i := upper_lines b.one k u
  obtain ⟨j,y,m⟩ := e (norm_nonneg _) i h
  have z := zero_lt_one.trans_le b.one
  have w : 0≤highSize N * ‖u‖ := mul_nonneg (rpow_pos_of_pos z _).le (norm_nonneg _)
  let D := highInputs k N u
  have f : Profile 1 (TimeAlgebra.weight 1 k N) (highSize N*‖u‖)
      (correction 1 d l (fullSlot D .y)) := by
    have g : Profile 1 (TimeAlgebra.weight 1 k N) (N^(-(25/100:ℝ))*‖u‖)
        (correction 1 d l (fullSlot D .y)) :=
      ⟨j,correction_even (y_even D) d l,y⟩
    exact g.mono (weighted_env _ _ _) (mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le b.one (by norm_num : -(25/100:ℝ)≤ -(1/100:ℝ)))
      (norm_nonneg _))
  have s : Profile 1 (envelope k N) (highSize N*‖u‖) (massSpectrum N D d l) :=
    ⟨m.joint,mass_spectrum_even D N d l,m.bound⟩
  obtain ⟨v,g,o⟩ := pack_pair w f s
  exact ⟨v,⟨o,g,error_rows b h n a r o⟩,fun x hx =>
    raw_injective (base_env _ _) (hx.exact.trans o.symm)⟩

end

end SpectralData

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SpectralData.mass_even
#print axioms MigrationGeometry.Carrier.SpectralData.correction_even
#print axioms MigrationGeometry.Carrier.SpectralData.mass_spectrum_even
#print axioms MigrationGeometry.Carrier.SpectralData.raw_injective
#print axioms MigrationGeometry.Carrier.SpectralData.pack_source
#print axioms MigrationGeometry.Carrier.SpectralData.pack_pair
#print axioms MigrationGeometry.Carrier.SpectralData.force_pair
#print axioms MigrationGeometry.Carrier.SpectralData.error_rows
#print axioms MigrationGeometry.Carrier.SpectralData.high_error
