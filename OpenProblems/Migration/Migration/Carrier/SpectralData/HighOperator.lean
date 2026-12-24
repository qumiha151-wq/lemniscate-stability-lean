import Migration.Carrier.SpectralData.HighResidual

/-! # A complex linear error operator with a negative power bound on the whole source space -/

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

theorem inverse_injective {f g : ℝ → ℂ} (a : Integrable f) (b : Integrable g)
    (i : Continuous f) (j : Continuous g)
    (e : TimeFourier.inverse f = TimeFourier.inverse g) : f=g := by
  have d : transform (f-g)=0 := by
    funext ξ
    have m := inverse_sub a b (-ξ)
    rw [e,sub_self,TimeFourier.inverse,neg_neg] at m
    have p : ((↑(2*π:ℝ)):ℂ)⁻¹≠0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    rw [formula]
    exact (mul_eq_zero.mp m).resolve_left p
  have m := inverse_transform (a.sub b) (by rw [d]; exact integrable_zero _ _ _) (i.sub j)
  rw [d] at m
  exact sub_eq_zero.mp (m.symm.trans (funext inverse_zero))

structure Trace (U f : ℝ → ℝ → ℂ) : Prop where
  joint : Continuous (Function.uncurry U)
  int : ∀ q, Integrable (fun ξ => U ξ q)
  time : ∀ t q, TimeFourier.inverse (fun ξ => U ξ q) t=f t q

namespace Trace

theorem unique (a : Trace U f) (b : Trace V f) : U=V := by
  funext ξ q
  have d : Continuous (fun ξ : ℝ => (ξ,q)) := continuous_id.prodMk continuous_const
  have m := inverse_injective (a.int q) (b.int q) (a.joint.comp d) (b.joint.comp d)
    (funext fun t => (a.time t q).trans (b.time t q).symm)
  exact congrFun m ξ

theorem add (a : Trace U f) (b : Trace V g) :
    Trace (fun ξ q => U ξ q+V ξ q) (fun t q => f t q+g t q) :=
  ⟨a.joint.add b.joint,fun q => (a.int q).add (b.int q),
    fun t q => (inverse_add (a.int q) (b.int q) t).trans
      (congrArg₂ (·+·) (a.time t q) (b.time t q))⟩

theorem scale (a : Trace U f) (z : ℂ) :
    Trace (fun ξ q => z*U ξ q) (fun t q => z*f t q) :=
  ⟨a.joint.const_mul _,fun q => (a.int q).const_mul _,
    fun t q => (inverse_scale _ _ _).trans (congrArg (z*·) (a.time t q))⟩

theorem linear (a : Trace U f) (b : Trace V g) (c : Trace W h)
    (e : ∀ t q, h t q=z*f t q+g t q) (ξ q : ℝ) :
    W ξ q=z*U ξ q+V ξ q := by
  have y := (a.scale z).add b
  rw [show (fun t q => z*f t q+g t q)=h from (funext fun t => funext (e t)).symm] at y
  exact congrFun (congrFun (c.unique y) ξ) q

theorem swept (a : Swept d l G A X) :
    Trace (TimeSynthesis.spectrum d l G) (realize d G) := ⟨a.joint,a.integrable,a.exact_at⟩

end Trace

end

/-! ## Linearity of arbitrary moving slices and of their differentiated error -/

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

theorem realize_linear (a : Slices N A S X F) (b : Slices N K S X G)
    (y : ∀ t, d t ∈ Icc (lower N) (upper N)) (i : Integrable X)
    (e : ∀ η q δ, H η q δ=z*F η q δ+G η q δ) (t q : ℝ) :
    realize d H t q=z*realize d F t q+realize d G t q := by
  have x := a.slice_int (y t) i q
  have w := b.slice_int (y t) i q
  simp only [realize,e,inverse_add (x.const_mul z) w,inverse_scale]

theorem slice_trace (a : Slices N A S X F) (n : 2≤N) (r : 49≤J)
    (m : SlowHeat.Parameters.Control J N B c d l) (j : ∀ ξ, X ξ≤1) (i : Integrable X) :
    Trace (TimeSynthesis.spectrum d l F) (realize d F) := by
  have y (q : ℝ) := sweep_formula n r m a.scale (fun η => a.bound η q)
    a.size j (a.cont_at q) i
  exact ⟨sweep_joint (by linarith) (by omega) m a.scale a.bound a.size j a.cont i,
    fun q => (y q).2.1,fun t q => (y q).2.2 t⟩

theorem spectrum_linear (a : Slices N A S X F) (b : Slices N K S X G)
    (p : Slices N L S X H) (n : 2≤N) (r : 49≤J)
    (m : SlowHeat.Parameters.Control J N B c d l) (j : ∀ ξ, X ξ≤1) (i : Integrable X)
    (e : ∀ η q δ, H η q δ=z*F η q δ+G η q δ) (ξ q : ℝ) :
    TimeSynthesis.spectrum d l H ξ q=
      z*TimeSynthesis.spectrum d l F ξ q+TimeSynthesis.spectrum d l G ξ q :=
  (slice_trace a n r m j i).linear (slice_trace b n r m j i)
    (slice_trace p n r m j i) (realize_linear a b m.range i e) ξ q

theorem change_linear (a : Slices N A S (envelope k N) F) (b : Slices N K S (envelope k N) G)
    (p : Slices N L S (envelope k N) H) (n : 2≤N) (r : 49≤J)
    (m : SlowHeat.Parameters.Control J N B c d l) (o : 2≤k)
    (e : ∀ η q δ, H η q δ=z*F η q δ+G η q δ) (ξ q : ℝ) :
    correction 1 d l H ξ q=z*correction 1 d l F ξ q+correction 1 d l G ξ q := by
  have v (η q δ : ℝ) : incoming H η q δ = z*incoming F η q δ+incoming G η q δ := by
    rw [incoming,incoming,incoming,e]
    ring
  rw [a.frequency_id n r m o,b.frequency_id n r m o,p.frequency_id n r m o,
    spectrum_linear a b p n r m (envelope_one _ _) (envelope_integrable n (by omega)) e,
    spectrum_linear a.weighted_input b.weighted_input p.weighted_input n r m
      (TimeAlgebra.weight_le_one le_rfl _ _) (TimeAlgebra.weight_integrable n o le_rfl) v]
  ring

end

/-! ## Linearity of both inverse families before temporal synthesis -/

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

theorem component_linear (X : ℝ → ℝ) (z : ℂ) (u v : Source) (i : Port) (η : ℝ) :
    component X (z • u+v) i η=z • component X u i η + component X v i η := by
  apply BoundedContinuousFunction.ext
  intro q
  simp only [BoundedContinuousFunction.add_apply,BoundedContinuousFunction.smul_apply,
    smul_eq_mul,component_eval,raw_add,raw_smul]

theorem encode_linear (X : ℝ → ℝ) (z : ℂ) (u v : Source) (η : ℝ) :
    (encode X (z • u+v) η).pole = z • (encode X u η).pole + (encode X v η).pole ∧
    (encode X (z • u+v) η).flat = z • (encode X u η).flat + (encode X v η).flat ∧
    (encode X (z • u+v) η).ramp = z • (encode X u η).ramp + (encode X v η).ramp := by
  refine ⟨Subtype.ext ?_,Subtype.ext ?_,Subtype.ext ?_⟩ <;> funext i <;>
    cases i <;> simp [encode,component_linear]

theorem load_linear (X : ℝ → ℝ) (z : ℂ) (u v : Source) (η δ : ℝ) :
    (encode X (z • u+v) η).load δ =
      z • (encode X u η).load δ+(encode X v η).load δ := by
  obtain ⟨a,b,c⟩ := encode_linear X z u v η
  simp only [Split.load,a,b,c,map_add,map_smul,smul_add]
  abel

theorem drop_linear (f g : Data) (z : ℂ) :
    dropHeight (z • f+g) = z • dropHeight f+dropHeight g := by
  apply Subtype.ext
  funext i
  by_cases h : i=.G <;> simp [dropHeight,h]

theorem low_linear (X : ℝ → ℝ) (z : ℂ) (u v : Source) (η : ℝ) :
    (encode X (z • u+v) η).low = z • (encode X u η).low+(encode X v η).low := by
  obtain ⟨_,b,c⟩ := encode_linear X z u v η
  simp only [Split.low,b,c,map_add,map_smul]
  rw [←drop_linear,smul_add,add_add_add_comm]

theorem all_linear (X : ℝ → ℝ) (z : ℂ) (u v : Source) (η δ : ℝ) :
    all (encode X (z • u+v) η) (frequency η) δ =
      z • all (encode X u η) (frequency η) δ+all (encode X v η) (frequency η) δ := by
  simp only [all,load_linear,map_add,map_smul]

theorem reduced_linear (X : ℝ → ℝ) (z : ℂ) (u v : Source) (η δ : ℝ) :
    reduced (encode X (z • u+v) η) (frequency η) δ =
      z • reduced (encode X u η) (frequency η) δ+reduced (encode X v η) (frequency η) δ := by
  simp only [reduced,low_linear,map_add,map_smul]

end

/-! ## Complex linearity of the two moving correction spectra -/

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

theorem slot_linear (X : ℝ → ℝ) (z : ℂ) (u v : Source) (i : Slot) (η q δ : ℝ) :
    fullSlot (encode X (z • u+v)) i η q δ =
      z*fullSlot (encode X u) i η q δ+fullSlot (encode X v) i η q δ := by
  simp only [fullSlot,all_linear]
  rfl

theorem scaled_linear (X : ℝ → ℝ) (z : ℂ) (u v : Source) (N η q δ : ℝ) :
    scaledMass N (encode X (z • u+v)) η q δ =
      z*scaledMass N (encode X u) η q δ+scaledMass N (encode X v) η q δ := by
  have y : ((encode X (z • u+v) η).load δ).val .P q =
      z*((encode X u η).load δ).val .P q+((encode X v η).load δ).val .P q := by
    rw [load_linear]
    rfl
  simp only [scaledMass,totalMass,y,slot_linear]
  ring

theorem mass_map {w : ℂ} (b : Thin N w) (m : SlowHeat.Parameters.Control J N B c d l)
    (n : 2≤N) (a : 2≤k) (r : k+55≤J) (z : ℂ) (u v : Source) (ξ q : ℝ) :
    let T := fun x => massSpectrum N (highInputs k N x) d l
    T (z • u+v) ξ q=z*T u ξ q+T v ξ q := by
  have i (x : Source) := upper_lines b.one k x
  have e (x : Source) := ((i x).unweighted (norm_nonneg _) b).2
  have g (x : Source) := (i x).mass_price (norm_nonneg _) b n r m a
  have j (x : Source) := (i x).high_errors (norm_nonneg _) b n r m
  have s (x : Source) := (i x).high_time (norm_nonneg _) b n (by omega) m a 0 0
  have y (x : Source) := (upper_ratio (zero_lt_one.trans_le b.one)).product_slices
    (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (j x 0 0).2) (envelope_pos _ _ _))
    (s x).2.2.2 (fun η p => (j x η p).2)
  have h (η p δ : ℝ) :
      TimeSynthesis.massError N (highInputs k N (z • u+v)) d l η p δ =
        z*TimeSynthesis.massError N (highInputs k N u) d l η p δ+
          TimeSynthesis.massError N (highInputs k N v) d l η p δ := by
    simp only [TimeSynthesis.massError,TimeSynthesis.product,TimeSynthesis.primitive,highInputs,
      change_linear (e u) (e v) (e (z • u+v)) n (by omega) m a
        (scaled_linear _ z u v N)]
    ring
  exact (Trace.swept (g u)).linear (Trace.swept (g v)) (Trace.swept (g (z • u+v)))
    (realize_linear (y u) (y v) m.range (envelope_integrable n (by omega)) h) ξ q

end

/-! ## A bounded high-frequency error operator on the original complex data space -/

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

theorem error_linear {w : ℂ} (b : Thin N w) (m : SlowHeat.Parameters.Control J N B c d l)
    (n : 2≤N) (a : 2≤k) (r : k+55≤J) (z : ℂ) (u v : Source) (i : Port) (ξ q : ℝ) :
    errorDensities k N d l (z • u+v) i ξ q=
      z*errorDensities k N d l u i ξ q+errorDensities k N d l v i ξ q := by
  have e (x : Source) := ((upper_lines b.one k x).unweighted (norm_nonneg _) b).1
  cases i
  · simp [errorDensities,pair]
  · exact change_linear (e u) (e v) (e _) n (by omega) m a (slot_linear _ z u v .y) ξ q
  · simp [errorDensities,pair]
  · simp [errorDensities,pair]
  simp only [errorDensities,pair,mass_map b m n a r z u v ξ q]
  ring

theorem bounded_end {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → Source} (a : 0≤K) (b : ∀ u, ‖F u‖≤K*‖u‖)
    (e : ∀ (z : ℂ) u v, F (z • u+v)=z • F u+F v) :
    ∃ T : E →L[ℂ] Source, ‖T‖≤K ∧ ∀ u, T u=F u := by
  have y : F 0=0 := norm_le_zero_iff.mp (by simpa using b 0)
  let M : E →ₗ[ℂ] Source := {
    toFun := F
    map_add' := fun x y => by simpa using e 1 x y
    map_smul' := fun z x => by simpa [y] using e z x 0 }
  exact ⟨M.mkContinuous K b,ContinuousLinearMap.opNorm_le_bound _ a b,fun _ => rfl⟩

theorem high_operator (p : 0≤B) (c : ℕ → ℝ) (a : 2≤k) (r : k+55≤J) :
    ∀ᶠ N : ℝ in atTop, ∀ {d : ℝ → ℝ} {l : ℝ}, SlowHeat.Parameters.Control J N B c d l →
    ∃ T : Source →L[ℂ] Source, ‖T‖≤highSize N ∧ ∀ u, HighError k N d l u (T u) := by
  filter_upwards [high_error p c a r,eventually_thin,eventually_ge_atTop 2] with N h b n
  intro d l m
  choose F e using fun u => (h m u).exists
  have y (z : ℂ) (u v : Source) : F (z • u+v) = z • F u + F v := by
    apply raw_injective (base_env k N)
    funext i ξ q
    rw [raw_add,raw_smul,(e u).exact,(e v).exact,(e _).exact,error_linear b m n a r]
  obtain ⟨T,t,s⟩ := bounded_end (rpow_pos_of_pos (zero_lt_one.trans_le b.one)
      (-(1/100:ℝ))).le (fun u => (e u).small) y
  exact ⟨T,t,fun u => by rw [s]; exact e u⟩

end

end SpectralData

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SpectralData.inverse_injective
#print axioms MigrationGeometry.Carrier.SpectralData.Trace.unique
#print axioms MigrationGeometry.Carrier.SpectralData.Trace.linear
#print axioms MigrationGeometry.Carrier.SpectralData.realize_linear
#print axioms MigrationGeometry.Carrier.SpectralData.spectrum_linear
#print axioms MigrationGeometry.Carrier.SpectralData.change_linear
#print axioms MigrationGeometry.Carrier.SpectralData.encode_linear
#print axioms MigrationGeometry.Carrier.SpectralData.load_linear
#print axioms MigrationGeometry.Carrier.SpectralData.low_linear
#print axioms MigrationGeometry.Carrier.SpectralData.all_linear
#print axioms MigrationGeometry.Carrier.SpectralData.reduced_linear
#print axioms MigrationGeometry.Carrier.SpectralData.slot_linear
#print axioms MigrationGeometry.Carrier.SpectralData.scaled_linear
#print axioms MigrationGeometry.Carrier.SpectralData.mass_map
#print axioms MigrationGeometry.Carrier.SpectralData.error_linear
#print axioms MigrationGeometry.Carrier.SpectralData.bounded_end
#print axioms MigrationGeometry.Carrier.SpectralData.high_operator
