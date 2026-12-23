import Migration.Carrier.TimeSynthesis.HighSystem

/-! # A complete space of continuous spectra with arbitrary envelope and reflection sign -/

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

theorem section_norm (F : ℝ → BC) (p : ∀ ξ, Function.Periodic (⇑(F ξ)) (2*π))
    (h : Continuous (fun z : ℝ × ℝ => F z.1 z.2)) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro ξ
  rw [Metric.continuousAt_iff]
  intro ε e
  have z := half_pos e
  let I := Icc (0:ℝ) (0+2*π)
  let S := {r : ℝ × ℝ | dist (F r.1 r.2) (F ξ r.2) < ε/2}
  have o : IsOpen S :=
    isOpen_lt (h.dist ((F ξ).continuous.comp continuous_snd)) continuous_const
  have u : ({ξ} : Set ℝ) ×ˢ I ⊆ S := by
    rintro ⟨x,q⟩ ⟨rfl : x=ξ,_⟩
    exact (dist_self _).trans_lt z
  obtain ⟨V,W,v,_,a,b,c⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc o u
  obtain ⟨δ,m,r⟩ := Metric.isOpen_iff.mp v ξ (a rfl)
  refine ⟨δ,m,fun η y => lt_of_le_of_lt ((BoundedContinuousFunction.dist_le z.le).mpr ?_)
    (half_lt_self e)⟩
  intro q
  have f := (p η).sub (p ξ)
  have g : (⇑(F η) - ⇑(F ξ)) q ∈ Set.range (⇑(F η) - ⇑(F ξ)) := mem_range_self q
  rw [← f.image_Icc (by positivity) 0] at g
  obtain ⟨x,j,s⟩ := g
  have l : dist (F η x) (F ξ x)<ε/2 := c (show (η,x) ∈ V ×ˢ W from ⟨r y,b j⟩)
  rw [dist_eq_norm_sub] at l ⊢
  simpa only [Pi.sub_apply] using (show ‖(⇑(F η) - ⇑(F ξ)) q‖≤ε/2 by rw [← s]; exact l.le)

theorem data_norm (F : ℝ → Data)
    (h : ∀ i, Continuous (fun z : ℝ × ℝ => (F z.1).val i z.2)) : Continuous F := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => section_norm (fun ξ => (F ξ).val i)
    (fun ξ => (symmetry_data _ i).per) (h i)

end

/-! ## The closed space of normalized continuous Fourier densities of specified parity -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ} {D : ℝ → Split}
open BoundedContinuousFunction

abbrev Plane := BoundedContinuousFunction (ℝ × ℝ) ℂ

def symmetryPlane (σ : ℂ) : Submodule ℂ Plane where
  carrier := {U | ∀ ξ, Parity σ (fun q => U (ξ,q))}
  zero_mem' := fun _ => ⟨fun _ => rfl,fun _ => (mul_zero _).symm⟩
  add_mem' {u v} h i ξ := by
    constructor
    · intro q
      simp only [BoundedContinuousFunction.add_apply,(h ξ).per q,(i ξ).per q]
    intro q
    simp only [BoundedContinuousFunction.add_apply,(h ξ).flip q,(i ξ).flip q,mul_add]
  smul_mem' a u h ξ := by
    constructor
    · intro q
      simp only [BoundedContinuousFunction.smul_apply,(h ξ).per q]
    intro q
    simp only [BoundedContinuousFunction.smul_apply,(h ξ).flip q,smul_eq_mul,mul_left_comm]

theorem closed_plane (σ : ℂ) : IsClosed (symmetryPlane σ : Set Plane) := by
  change IsClosed {f : Plane | ∀ ξ, Parity σ (fun q => f (ξ,q))}
  apply closed_each
  intro ξ
  rw [show {f : Plane | Parity σ (fun q => f (ξ,q))} =
    {f | ∀ q, f (ξ,q+2*π) = f (ξ,q)} ∩ {f | ∀ q, f (ξ,π-q)=σ*f (ξ,q)} from
    Set.ext fun _ => ⟨fun h => ⟨h.per,h.flip⟩,fun h => ⟨h.1,h.2⟩⟩]
  have e (x : ℝ) : Continuous (fun f : Plane => f (ξ,x)) := (evalCLM ℂ _).continuous
  exact (closed_each fun q => isClosed_eq (e _) (e _)).inter
    (closed_each fun q => isClosed_eq (e _) ((e _).const_mul _))

abbrev Signal (σ : ℂ) := ↥(symmetryPlane σ)

instance (σ : ℂ) : CompleteSpace (Signal σ) := (closed_plane σ).isComplete.completeSpace_coe

def sample (U : Signal σ) (ξ q : ℝ) := U.val (ξ,q)

theorem sample_cont (U : Signal σ) : Continuous (Function.uncurry (sample U)) :=
  U.val.continuous

theorem sample_parity (U : Signal σ) (ξ : ℝ) : Parity σ (sample U ξ) := U.property ξ

theorem sample_le (U : Signal σ) (ξ q : ℝ) : ‖sample U ξ q‖ ≤ ‖U‖ :=
  U.val.norm_coe_le_norm _

theorem sample_ext {U V : Signal σ} (h : ∀ ξ q, sample U ξ q = sample V ξ q) : U=V :=
  Subtype.ext (BoundedContinuousFunction.ext fun z => h z.1 z.2)

end

/-! ## Normalizing an arbitrary positive continuous envelope and recovering its exact norm -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ} {D : ℝ → Split}
open BoundedContinuousFunction

structure Profile (σ : ℂ) (X : ℝ → ℝ) (K : ℝ) (U : ℝ → ℝ → ℂ) : Prop where
  joint : Continuous (Function.uncurry U)
  parity : ∀ ξ, Parity σ (U ξ)
  bound : ∀ ξ q, ‖U ξ q‖ ≤ K*X ξ

structure Envelope (X : ℝ → ℝ) : Prop where
  cont : Continuous X
  pos : ∀ ξ, 0<X ξ

def readout (X : ℝ → ℝ) (U : Signal σ) (ξ q : ℝ) := (X ξ:ℂ)*sample U ξ q

theorem readout_profile (U : Signal σ) (m : Envelope X) : Profile σ X ‖U‖ (readout X U) := by
  refine ⟨(Complex.continuous_ofReal.comp (m.cont.comp continuous_fst)).mul (sample_cont U),
    fun ξ => ?_,fun ξ q => ?_⟩
  · constructor
    · intro q
      rw [readout,readout,(sample_parity U ξ).per q]
    intro q
    rw [readout,readout,(sample_parity U ξ).flip q,mul_left_comm]
  rw [readout,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (m.pos ξ),mul_comm]
  exact mul_le_mul_of_nonneg_right (sample_le U ξ q) (m.pos ξ).le

theorem Profile.pack (h : Profile σ X K U) (m : Envelope X) :
    ∃ u : Signal σ, ‖u‖ ≤ K ∧ readout X u = U := by
  let F (z : ℝ × ℝ) := U z.1 z.2 / (X z.1:ℂ)
  have a (ξ : ℝ) := Complex.ofReal_ne_zero.mpr (m.pos ξ).ne'
  have c : Continuous F := h.joint.div
    (Complex.continuous_ofReal.comp (m.cont.comp continuous_fst)) (fun z => a z.1)
  have b (z : ℝ × ℝ) : ‖F z‖ ≤ K := by
    dsimp only [F]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (m.pos _),
      div_le_iff₀ (m.pos _)]
    exact h.bound _ _
  let V := ofNormedAddCommGroup F c K b
  have v : V ∈ symmetryPlane σ := by
    intro ξ
    change Parity σ (fun q => U ξ q/(X ξ:ℂ))
    constructor
    · intro q
      simp only [(h.parity ξ).per q]
    intro q
    rw [(h.parity ξ).flip q,mul_div_assoc]
  have k := (norm_nonneg _).trans (b (0,0))
  refine ⟨⟨V,v⟩,(BoundedContinuousFunction.norm_le k).mpr b,?_⟩
  exact funext fun ξ => funext fun q => mul_div_cancel₀ _ (a ξ)

theorem readout_inj (m : Envelope X) : Function.Injective (readout (σ:=σ) X) := by
  intro U V e
  exact sample_ext fun ξ q => mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (m.pos ξ).ne')
    (congrFun (congrFun e ξ) q)

theorem Profile.mono (h : Profile σ X A U) (m : Envelope X) (a : A≤B) : Profile σ X B U :=
  ⟨h.joint,h.parity,fun ξ q => (h.bound ξ q).trans
    (mul_le_mul_of_nonneg_right a (m.pos _).le)⟩

theorem base_env (k : ℕ) (N : ℝ) : Envelope (envelope k N) :=
  ⟨envelope_cont _ _,envelope_pos _ _⟩

theorem weighted_env (ℓ k : ℕ) (N : ℝ) : Envelope (TimeAlgebra.weight ℓ k N) :=
  ⟨(μ_continuous.pow _).mul (envelope_cont _ _),TimeAlgebra.weight_pos _ _ _⟩

theorem negative_env (ℓ k : ℕ) (N : ℝ) : Envelope (negative ℓ k N) :=
  ⟨(envelope_cont _ _).div (μ_continuous.pow _) (fun η => (pow_pos (μ_pos η) _).ne'),
    negative_pos _ _ _⟩

end

end SpectralData

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SpectralData.section_norm
#print axioms MigrationGeometry.Carrier.SpectralData.data_norm
#print axioms MigrationGeometry.Carrier.SpectralData.closed_plane
#print axioms MigrationGeometry.Carrier.SpectralData.sample_le
#print axioms MigrationGeometry.Carrier.SpectralData.sample_ext
#print axioms MigrationGeometry.Carrier.SpectralData.readout_profile
#print axioms MigrationGeometry.Carrier.SpectralData.Profile.pack
#print axioms MigrationGeometry.Carrier.SpectralData.readout_inj
#print axioms MigrationGeometry.Carrier.SpectralData.weighted_env
#print axioms MigrationGeometry.Carrier.SpectralData.negative_env
