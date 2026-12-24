import Migration.Carrier.LowMass.MovingBalance

/-! # All three low equations with a vanishing endomorphism of the original source space -/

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

theorem continuous_inverse (h : Profile σ X K U) (i : Integrable X) (t : ℝ) :
    Continuous (invert U t) := by
  unfold invert TimeFourier.inverse
  apply Continuous.const_mul
  apply continuous_of_dominated (bound:=fun η => K*X η)
  · exact fun q => (kernel_integrable ((profile_trace h i).int q) (-t)).aestronglyMeasurable
  · exact fun q => Eventually.of_forall fun η => by
      rw [norm_mul,kernel_norm,one_mul]; exact h.bound η q
  · exact i.const_mul _
  exact Eventually.of_forall fun η => (at_line h η).const_mul _

structure Jet (F : Slot → ℝ → ℂ) : Prop where
  cont : ∀ i, Continuous (F i)
  flip : ∀ i, Parity i.sign (F i)
  trace : ∀ q, F .b q=F .b 0+si q*F .r q
  height : ∀ q, HasDerivAt (F .y) (F .z q) q
  slope : ∀ q, HasDerivAt (F .z) (F .zq q) q
  density : ∀ q, HasDerivAt (F .b) (F .bq q) q
  current : ∀ q, HasDerivAt (F .current) (F .source q) q

theorem Jet.realize {F : Slot → ℝ → ℂ} (v : Jet F) :
    ∃ y : State, ∀ i, ⇑(y.val i)=F i := by
  choose A _ h using fun i => Chart.data_bound (v.flip i) (v.cont i)
  let f (i : Slot) := BoundedContinuousFunction.ofNormedAddCommGroup (F i) (v.cont i) (A i) (h i)
  have m : f ∈ space := ⟨⟨⟨⟨⟨v.flip,v.trace⟩,v.height⟩,v.slope⟩,v.density⟩,v.current⟩
  exact ⟨⟨f,m⟩,fun _ => rfl⟩

def fields (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) (t : ℝ) : Slot → ℝ → ℂ
  | .y => LowHeight.height k N d l u t
  | .z => gradient k N d l u t
  | .zq => curvature k N d l u t
  | .b => fun q => (ground k N d u t).val .b q+shiftB k N d l u t
  | .bq => (ground k N d u t).val .bq
  | .r => (ground k N d u t).val .r
  | .current => repairI k N d l u t
  | .source => repairT k N d l u t

end

/-! ## The corrected low state is a spatial jet with the required traces -/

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
theorem field_cont (u : Source) (t : ℝ) (i : Slot) : Continuous (fields k N d l u t i) := by
  have c := height_jet b u t
  have m (j : Slot) := ((ground k N d u t).val j).continuous
  cases i
  · exact continuous_iff_continuousAt.mpr fun q => (c q).1.continuousAt
  · exact continuous_iff_continuousAt.mpr fun q => (c q).2.1.continuousAt
  · have e := (driven_majorant b).sub (lower_order b.one (LowHeight.response b).1)
    exact continuous_inverse (e.profile u) (b.integral (by decide)) t
  · exact (m .b).add continuous_const
  · exact m .bq
  · exact m .r
  · exact continuous_iff_continuousAt.mpr fun q => (repair_equation b u t q).1.continuousAt
  obtain ⟨_,h,g⟩ := (anchor_band b.thin k u).2.shift.envelope
  have v := time_weight b.one (balanced_action.lift (residue_data b).1)
  have y := envelope_integrable (k:=k) b.n (by have := b.a; omega)
  exact (continuous_inverse g h t).add (continuous_inverse (v.profile u) y t)

include b in
theorem field_jet (u : Source) (t : ℝ) : Jet (fields k N d l u t) := by
  have a := height_jet b u t
  let c := ground k N d u t
  refine ⟨field_cont b u t,?_,?_,fun q => (a q).1,fun q => (a q).2.1,
    fun q => (db c q).add_const (shiftB k N d l u t),fun q => (repair_equation b u t q).1⟩
  · intro i
    obtain ⟨y,z,h⟩ := height_symmetry b u t
    obtain ⟨v,w⟩ := repair_symmetry b u t
    cases i
    · exact y
    · exact z
    · exact h
    · have e := symmetry_state c .b
      constructor <;> intro q <;> simp only [fields,Slot.sign,one_mul]
      · exact congrArg (·+_) (e.per q)
      have j := e.flip q
      simp only [Slot.sign,one_mul] at j
      exact congrArg (·+_) j
    · exact symmetry_state c .bq
    · exact symmetry_state c .r
    · exact v
    exact w
  intro q
  simp only [fields,state_trace (ground k N d u t) q]
  ring

def lowStateAt (b : Setting k J N B c d l) (u : Source) (t : ℝ) : State :=
  (field_jet b u t).realize.choose

theorem low_read (b : Setting k J N B c d l) (u : Source) (t : ℝ) (i : Slot) :
    ⇑((lowStateAt b u t).val i)=fields k N d l u t i :=
  (field_jet b u t).realize.choose_spec i

end

/-! ## The complete low equation for the reconstructed state -/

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

def defects (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) : Port → ℝ → ℝ → ℂ
  | .j₀ => errJ k N d l u
  | .p => errP k N d l u
  | _ => fun _ _ => 0

theorem defect_rows (e : raw (envelope k N) v=defects k N d l u) (t q : ℝ) :
    force (envelope k N) d v .G t q = 0 ∧
    force (envelope k N) d v .J t q = invert (errJ k N d l u) t q ∧
    force (envelope k N) d v .P t q = (R (d t) q:ℂ)*invert (errP k N d l u) t q := by
  simp only [force,assemble,physical,e,defects,inverse_zero,mul_zero,add_zero,invert,and_self]

theorem low_equation (b : Setting k J N B c d l)
    (e : raw (envelope k N) v=defects k N d l u) :
    let L := fun i t q =>
      force (lowerBand k N) d u i t q+force (envelope k N) d v i t q
    Equation d (lowStateAt b u) (L .G) (L .J) (L .P) := by
  have m (t q : ℝ) : bare (d t) (lowStateAt b u t) q +
      (force (lowerBand k N) d u .P t q+force (envelope k N) d v .P t q)=
      repairH k N d l u t q := by
    simp only [bare,low_read,fields,(defect_rows e t q).2.2,←mul_assoc]
    exact repaired_mass b u t q
  constructor
  · intro t q
    simp only [fixed_g,low_read,fields,(defect_rows e t q).1,add_zero]
    exact height_equation b u t q
  · intro t q
    simp only [low_read,fields,(defect_rows e t q).2.1]
    exact repaired_middle b u t q
  intro t q
  dsimp only
  simp only [m,low_read,fields]
  exact (repair_equation b u t q).2

end

/-! ## A small endomorphism of precisely the original input space -/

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

def Small (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (N : ℝ) : Prop :=
  costJ J k B c N*(cutoff N*upper N) ≤ highSize N ∧
  costP J k B c N*upper N^2 ≤ highSize N

theorem small_eventually (p : 0≤B) (J k : ℕ) (c : ℕ → ℝ) :
    ∀ᶠ N in atTop, Small J k B c N := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (costJ_log p J k c).absorb (by norm_num : -(3/100:ℝ) < -(1/100:ℝ)),
    (costP_log p J k c).absorb (by norm_num : -(154/100:ℝ) < -(1/100:ℝ))] with N n e f
  have h : upper N^2=N^(-(154/100):ℝ) := by
    rw [sq,upper,←Real.rpow_add n]
    norm_num
  unfold Small
  rw [small_power n,h]
  exact ⟨e,f⟩

include b in
theorem pack_error (h : Small J k B c N) (u : Source) :
    ∃ v : Source, ‖v‖ ≤ highSize N*‖u‖ ∧ raw (envelope k N) v=defects k N d l u := by
  have a := ((error_current b).1.mono (base_env _ _) h.1).profile u
  have z := ((error_mass b).1.mono (base_env _ _) h.2).profile u
  have m := mul_nonneg (show 0≤highSize N from (Real.rpow_pos_of_pos b.pos _).le) (norm_nonneg u)
  apply pack_source (base_env k N)
  intro i
  cases i
  · exact Profile.zero m (fun η => (envelope_pos _ _ _).le) _
  · exact Profile.zero m (fun η => mul_nonneg (envelope_pos _ _ _).le (μ_pos _).le) _
  · exact a
  · exact Profile.zero m (fun η => mul_nonneg (envelope_pos _ _ _).le (μ_pos _).le) _
  exact z

include b in
theorem defects_linear (a : ℂ) (u v : Source) (i : Port) (η q : ℝ) :
    defects k N d l (a • u+v) i η q =
      a*defects k N d l u i η q+defects k N d l v i η q := by
  cases i <;> simp only [defects,mul_zero,add_zero]
  · exact (error_current b).1.map _ _ _ _ _
  exact (error_mass b).1.map _ _ _ _ _

theorem low_error_operator (b : Setting k J N B c d l) (h : Small J k B c N) :
    ∃ E : Source →L[ℂ] Source, ‖E‖≤highSize N ∧ ∀ u,
      let L := fun i t q => force (lowerBand k N) d u i t q+force (envelope k N) d (E u) i t q
      Equation d (lowStateAt b u) (L .G) (L .J) (L .P) := by
  choose F m e using pack_error b h
  have r (z : ℂ) (u v : Source) : F (z • u+v)=z • F u+F v := by
    apply raw_injective (base_env k N)
    funext i η q
    rw [raw_add,raw_smul,e,e,e,defects_linear b]
  obtain ⟨E,y,v⟩ := bounded_end (show 0≤highSize N from (Real.rpow_pos_of_pos b.pos _).le) m r
  exact ⟨E,y,fun u => low_equation b (by rw [v]; exact e u)⟩

end

end LowMass

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LowMass.continuous_inverse
#print axioms MigrationGeometry.Carrier.LowMass.Jet.realize
#print axioms MigrationGeometry.Carrier.LowMass.field_cont
#print axioms MigrationGeometry.Carrier.LowMass.field_jet
#print axioms MigrationGeometry.Carrier.LowMass.low_read
#print axioms MigrationGeometry.Carrier.LowMass.defect_rows
#print axioms MigrationGeometry.Carrier.LowMass.low_equation
#print axioms MigrationGeometry.Carrier.LowMass.small_eventually
#print axioms MigrationGeometry.Carrier.LowMass.pack_error
#print axioms MigrationGeometry.Carrier.LowMass.defects_linear
#print axioms MigrationGeometry.Carrier.LowMass.low_error_operator
