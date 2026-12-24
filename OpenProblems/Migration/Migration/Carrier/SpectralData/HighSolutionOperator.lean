import Migration.Carrier.SpectralData.SolutionCoordinates

/-! # The high-frequency solution operator in the full split norm and its small error -/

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
variable {F H : ℝ → ℝ → ℝ → ℂ} {f g h : ℝ → ℝ → ℂ}
variable {L S : ℝ} {z : ℂ}
variable {w : ℂ} {op : Split → ℂ → ℝ → State}
variable {x y : Solution} {s : ℝ → State}
variable {F₀ : ℝ → State}

theorem second_split (p : 0<δ) (η q : ℝ) (s : State) :
    (R δ q:ℂ)⁻¹ * inspect η q δ s (.second false) + inspect η q δ s (.second true) =
      s.val .zq q := by
  have e := Complex.ofReal_ne_zero.mpr (Rpos p q).ne'
  have m := Complex.ofReal_ne_zero.mpr (Wpos p (μ_pos η) .J q).ne'
  simp only [inspect,observe,liftField,Bool.false_eq_true,if_false,if_true]
  rw [show (R δ q:ℂ)⁻¹ * ((R δ q:ℂ)*(W δ (μ η) .J q:ℂ)⁻¹*s.val .zq q) +
      (μ η:ℂ)*((R δ q:ℂ)*(W δ (μ η) .J q:ℂ)⁻¹*s.val .zq q) =
      (1+(μ η:ℂ)*R δ q)*((W δ (μ η) .J q:ℂ)⁻¹*s.val .zq q) by
    rw [←mul_assoc,←mul_assoc,inv_mul_cancel₀ e]; ring,
    show (1:ℂ)+μ η*R δ q=(W δ (μ η) .J q:ℂ) by simp [W],mul_inv_cancel_left₀ m]

theorem split_weight (η q δ : ℝ) : (1:ℂ)+μ η*R δ q=(W δ (μ η) .J q:ℂ) := by simp [W]

theorem current_split (p : 0<δ) (η q : ℝ) (s : State) :
    inspect η q δ s (.current false)+(R δ q:ℂ)*inspect η q δ s (.current true)=
      s.val .current q := by
  have m := Complex.ofReal_ne_zero.mpr (Wpos p (μ_pos η) .J q).ne'
  simp only [inspect,observe,liftField,Bool.false_eq_true,if_false,if_true]
  linear_combination (norm:=ring) (W δ (μ η) .J q:ℂ)⁻¹*s.val .current q*split_weight η q δ +
    s.val .current q*(mul_inv_cancel₀ m)

theorem quotient_split (p : 0<δ) (η q : ℝ) (s : State) :
    inspect η q δ s (.quotient false)+(R δ q:ℂ)*inspect η q δ s (.quotient true)=
      (R δ q:ℂ)^2*s.val .r q := by
  have m := Complex.ofReal_ne_zero.mpr (Wpos p (μ_pos η) .J q).ne'
  simp only [inspect,observe,liftField,Bool.false_eq_true,if_false,if_true]
  linear_combination (R δ q:ℂ)^2*(W δ (μ η) .J q:ℂ)⁻¹*s.val .r q*split_weight η q δ +
    (R δ q:ℂ)^2*s.val .r q*(mul_inv_cancel₀ m)

end

/-! ## Commuting both coefficients in each summand with the inverse transform -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ} {D : ℝ → Split}
open BoundedContinuousFunction
variable {χ : ℝ → ℝ}
variable {u v : Source} {i : Port} {Y : ℝ → ℝ}
variable {F H : ℝ → ℝ → ℝ → ℂ} {f g h : ℝ → ℝ → ℂ}
variable {L S : ℝ} {z : ℂ}
variable {w : ℂ} {op : Split → ℂ → ℝ → State}
variable {x y : Solution} {s : ℝ → State}
variable {F₀ : ℝ → State}

theorem reconstruct (h : ∀ t, Integrable (fun η => op (D η) (frequency η) (d t)))
    (p : ∀ t, 0<d t)
    (a : ∀ i t q, Integrable (fun η => partField op D i η q (d t)))
    (e : ∀ i t q, value k N x i t q=realize d (partField op D i) t q) :
    Records k N d x (bundle op D d) := by
  have y (i : Slot) (t q : ℝ) :
      (bundle op D d t).val i q =
        TimeFourier.inverse (fun η => (op (D η) (frequency η) (d t)).val i q) t :=
    slot_sum (h t) i q t
  constructor
  · intro t q
    exact (e _ _ _).trans (y .y t q).symm
  · intro t q
    exact (e _ _ _).trans (y .z t q).symm
  · intro t q
    rw [e,y,←inverse_scale]
    rfl
  · intro t q
    exact (e _ _ _).trans (y .b t 0).symm
  · intro t q
    rw [e,y,←inverse_scale]
    simp only [realize,partField,inspect,observe,R,sin_zero,abs_zero,zero_add]
  · intro t q
    rw [e,e,realize,realize,y]
    rw [←inverse_scale,←inverse_add ((a (.second false) t q).const_mul _) (a (.second true) t q)]
    exact congrArg (fun f => TimeFourier.inverse f t) (funext fun η => second_split (p t) η q _)
  · intro t q
    rw [e,e,realize,realize,y,←inverse_scale,
      ←inverse_add (a (.current false) t q) ((a (.current true) t q).const_mul _)]
    exact congrArg (fun f => TimeFourier.inverse f t) (funext fun η => current_split (p t) η q _)
  intro t q
  rw [e,e,realize,realize,y,←inverse_scale,←inverse_scale,
    ←inverse_add (a (.quotient false) t q) ((a (.quotient true) t q).const_mul _)]
  exact congrArg (fun f => TimeFourier.inverse f t) (funext fun η => quotient_split (p t) η q _)

end

/-! ## Time-integrated parity and absolute convergence of all output components -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ} {D : ℝ → Split}
open BoundedContinuousFunction
variable {χ : ℝ → ℝ}
variable {u v : Source} {i : Port} {Y : ℝ → ℝ}
variable {F H : ℝ → ℝ → ℝ → ℂ} {f g h : ℝ → ℝ → ℂ}
variable {L S : ℝ} {z : ℂ}
variable {w : ℂ} {op : Split → ℂ → ℝ → State}
variable {x y : Solution} {s : ℝ → State}
variable {F₀ : ℝ → State}

theorem spectrum_factor {y : ℝ} (h : ∀ η δ, G η q δ=z*G η y δ)
    (d : ℝ → ℝ) (l ξ : ℝ) :
    TimeSynthesis.spectrum d l G ξ q = z * TimeSynthesis.spectrum d l G ξ y := by
  have j (η ζ : ℝ) : shifts d l (G η q) ζ=z*shifts d l (G η y) ζ := by
    rw [show G η q=fun δ => z*G η y δ from funext (h η),shifts_scale]
  simp only [TimeSynthesis.spectrum,sweep,synthesize,Pi.add_apply,mix,j,h,integral_const_mul]
  ring

theorem spectrum_parity (h : ∀ η δ, Parity σ (fun q => G η q δ))
    (d : ℝ → ℝ) (l ξ : ℝ) : Parity σ (TimeSynthesis.spectrum d l G ξ) := by
  constructor
  · intro q
    have e (η δ : ℝ) : G η (q+2*π) δ=1*G η q δ := by
      rw [one_mul]
      exact (h η δ).per q
    exact (spectrum_factor e d l ξ).trans (one_mul _)
  intro q
  exact spectrum_factor (fun η δ => (h η δ).flip q) d l ξ

theorem part_profile {i : Part} (a : Swept d l (partField op D i) A X) :
    Profile i.sign X A (TimeSynthesis.spectrum d l (partField op D i)) :=
  ⟨a.joint,spectrum_parity (fun η δ => inspect_parity η δ _ i) _ _,a.bound⟩

theorem part_int (n : 2≤N) (a : 2≤k) (i : Part) : Integrable (Part.size k N i) := by
  have h := envelope_integrable n (by omega : 1≤k)
  have y := negative_int n (by omega : 1≤k) 1
  have b := TimeAlgebra.weight_integrable n a (by decide : 1≤2)
  cases i <;> try (rename_i z; cases z)
  all_goals first | exact h | exact y | exact b

theorem part_one (k : ℕ) (N : ℝ) (i : Part) (η : ℝ) : Part.size k N i η≤1 := by
  have b := TimeAlgebra.weight_le_one (by decide : 1≤2) k N η
  have a := envelope_one k N η
  have m := (negative_le 1 k N η).trans a
  cases i <;> try (rename_i z; cases z)
  all_goals first | exact a | exact b | exact m

theorem size_slices (h : Lines D (fun η => K*envelope k N η)) (p : 0≤K)
    (b : Thin N w) (i : Part) :
    Slices N (ceiling N*K) (budget N) (Part.size k N i) (partField all D i) ∧
    Slices N (ceiling N*K) (budget N) (Part.size k N i) (partField reduced D i) := by
  rw [←adjust_size]
  exact split_slices h p b i

end

/-! ## One common logarithmic bound for all high-band output coordinates -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ} {D : ℝ → Split}
open BoundedContinuousFunction
variable {χ : ℝ → ℝ}
variable {u v : Source} {i : Port} {Y : ℝ → ℝ}
variable {F H : ℝ → ℝ → ℝ → ℂ} {f g h : ℝ → ℝ → ℂ}
variable {L S : ℝ} {z : ℂ}
variable {w : ℂ} {op : Split → ℂ → ℝ → State}
variable {x y : Solution} {s : ℝ → State}
variable {F₀ : ℝ → State}

def basePrice (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (N : ℝ) :=
  TimeSynthesis.cost J k N B c (ceiling N) (budget N)

def fullPrice (J k : ℕ) (B : ℝ) (c : ℕ → ℝ) (N : ℝ) :=
  basePrice J k B c N + highCost J k 1 N B c (ceiling N) (budget N)

theorem basePrice_log (p : 0≤B) (J k : ℕ) (c : ℕ → ℝ) :
    LogBound (basePrice J k B c) :=
  LogBound.cost_bound LogBound.height LogBound.derivatives p J k c

theorem fullPrice_log (p : 0≤B) (J k : ℕ) (c : ℕ → ℝ) :
    LogBound (fullPrice J k B c) :=
  (basePrice_log p J k c).add
    (LogBound.high_bound LogBound.height LogBound.derivatives p J k 1 c)

theorem high_linear_price (J k : ℕ) (N B : ℝ) (c : ℕ → ℝ) (A S K : ℝ) :
    highCost J k 1 N B c (A*K) S=highCost J k 1 N B c A S*K := by
  rw [highCost,highCost,spread_linear]
  ring

theorem part_sweep {i : Part} (h : Slices N (ceiling N*K) (budget N) (Part.size k N i) G)
    (j : i≠.height) (n : 2≤N) (r : k+48≤J) (v : SlowHeat.Parameters.Control J N B c d l)
    (a : 2≤k) : Swept d l G (basePrice J k B c N*K) (Part.size k N i) := by
  rw [basePrice,←cost_linear]
  have e : Part.size k N i=envelope k N ∨ Part.size k N i=TimeAlgebra.weight 1 k N := by
    cases i <;> try (rename_i b; cases b)
    all_goals simp_all only [Part.size,ne_eq,not_true_eq_false,true_or,or_true]
  rcases e with e|e <;> rw [e] at h ⊢
  · exact h.base n r v (by omega)
  exact h.weighted n r v a (by decide)

theorem high_part_slices (b : Thin N w) (u : Source) (k : ℕ) (i : Part) :
    Slices N (ceiling N*‖u‖) (budget N) (Part.size k N i)
      (partField all (highInputs k N u) i) :=
  (size_slices (widen_lines (upper_lines b.one k u) (high_dom (norm_nonneg u) k N))
    (norm_nonneg _) b i).1

theorem high_part (b : Thin N w) (n : 2≤N) (r : k+55≤J)
    (v : SlowHeat.Parameters.Control J N B c d l) (a : 2≤k) (u : Source) (i : Part) :
    Profile i.sign (Part.size k N i) (fullPrice J k B c N*‖u‖)
      (TimeSynthesis.spectrum d l (partField all (highInputs k N u) i)) := by
  have g : Swept d l (partField all (highInputs k N u) .height)
      (highCost J k 1 N B c (ceiling N) (budget N)*‖u‖) (negative 1 k N) := by
    rw [←high_linear_price]
    exact ((upper_lines b.one k u).high_sweep (norm_nonneg u) b n (by omega) v (by omega)).1
  have f (i : Part) (h : i≠.height) :=
    part_sweep (high_part_slices b u k i) h n (by omega) v a
  rw [fullPrice,add_mul]
  by_cases e : i=.height
  · subst i
    have y : 0≤basePrice J k B c N*‖u‖ :=
      Swept.nonneg (k:=k) (N:=N) (f .density (by decide))
    exact (part_profile g).mono (negative_env _ _ _) (le_add_of_nonneg_left y)
  have m := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (g.bound 0 0))
    (negative_pos _ _ _ _)
  exact (part_profile (f i e)).mono (Part.env _ _ _) (le_add_of_nonneg_right m)

end

/-! ## The complete high-band output and exact physical interpretation -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ} {D : ℝ → Split}
open BoundedContinuousFunction
variable {χ : ℝ → ℝ}
variable {u v : Source} {i : Port} {Y : ℝ → ℝ}
variable {F H : ℝ → ℝ → ℝ → ℂ} {f g h : ℝ → ℝ → ℂ}
variable {L S : ℝ} {z : ℂ}
variable {w : ℂ} {op : Split → ℂ → ℝ → State}
variable {x y : Solution} {s : ℝ → State}
variable {F₀ : ℝ → State}

def highSpectra (k : ℕ) (N : ℝ) (d : ℝ → ℝ) (l : ℝ) (u : Source) (i : Part) :=
  TimeSynthesis.spectrum d l (partField all (highInputs k N u) i)

theorem high_records (b : Thin N w) (n : 2≤N) (r : k+55≤J)
    (m : SlowHeat.Parameters.Control J N B c d l) (a : 2≤k)
    (e : spectral k N x=highSpectra k N d l u) :
    Records k N d x (highState k N d u) := by
  have i (t : ℝ) := ((upper_lines b.one k u).integrals
    (high_dom (norm_nonneg u) k N) b (m.range t) n a).1
  apply reconstruct (op:=all) (D:=highInputs k N u) i (log_range m (zero_lt_one.trans_le b.one)).2.2
  · exact fun j t q => (high_part_slices b u k j).slice_int (m.range t) (part_int n a j) q
  intro j t q
  rw [value,e]
  exact (slice_trace (high_part_slices b u k j) n (by omega) m (part_one _ _ _)
    (part_int n a j)).time t q

theorem high_spectral_linear (b : Thin N w) (n : 2≤N) (r : k+55≤J)
    (m : SlowHeat.Parameters.Control J N B c d l) (a : 2≤k)
    (z : ℂ) (u v : Source) (i : Part) (ξ q : ℝ) :
    highSpectra k N d l (z • u+v) i ξ q =
      z*highSpectra k N d l u i ξ q+highSpectra k N d l v i ξ q :=
  spectrum_linear (high_part_slices b u k i) (high_part_slices b v k i)
    (high_part_slices b (z • u+v) k i) n (by omega) m (part_one _ _ _) (part_int n a i)
    (part_linear (upperBand k N) z u v i) ξ q

theorem spectral_linear (k : ℕ) (N : ℝ) (z : ℂ) (x y : Solution) (i : Part) (ξ q : ℝ) :
    spectral k N (z • x+y) i ξ q =
      z*spectral k N x i ξ q+spectral k N y i ξ q := by
  simp only [spectral,readout,Pi.add_apply,Pi.smul_apply,sample_add,sample_smul]
  ring

end

/-! ## A bounded solution operator together with the small source error operator -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ} {D : ℝ → Split}
open BoundedContinuousFunction
variable {χ : ℝ → ℝ}
variable {u v : Source} {i : Port} {Y : ℝ → ℝ}
variable {F H : ℝ → ℝ → ℝ → ℂ} {f g h : ℝ → ℝ → ℂ}
variable {L S : ℝ} {z : ℂ}
variable {w : ℂ} {op : Split → ℂ → ℝ → State}
variable {x y : Solution} {s : ℝ → State}
variable {F₀ : ℝ → State}

theorem build_operator {O : Source → Part → ℝ → ℝ → ℂ} (p : 0≤K)
    (a : ∀ u i, Profile i.sign (Part.size k N i) (K*‖u‖) (O u i))
    (e : ∀ (z : ℂ) u v i ξ q, O (z • u+v) i ξ q=z*O u i ξ q+O v i ξ q) :
    ∃ T : Source →L[ℂ] Solution, ‖T‖≤K ∧ ∀ u, spectral k N (T u)=O u := by
  choose F f g using fun u => pack_solution (O u) (a u)
  have m (z : ℂ) (u v : Source) : F (z • u+v)=z • F u+F v := by
    apply spectral_inj k N
    funext i ξ q
    rw [spectral_linear,g,g,g,e]
  have h : F 0=0 := norm_le_zero_iff.mp (by simpa using f 0)
  let T : Source →ₗ[ℂ] Solution := {
    toFun := F
    map_add' := fun u v => by simpa using m 1 u v
    map_smul' := fun z x => by simpa [h] using m z x 0 }
  exact ⟨T.mkContinuous K f,ContinuousLinearMap.opNorm_le_bound _ p f,g⟩

theorem high_solution (b : Thin N w) (n : 2≤N) (r : k+55≤J)
    (m : SlowHeat.Parameters.Control J N B c d l) (a : 2≤k) (f : 0≤fullPrice J k B c N) :
    ∃ T : Source →L[ℂ] Solution, ‖T‖≤fullPrice J k B c N ∧
      ∀ u, Records k N d (T u) (highState k N d u) := by
  obtain ⟨T,p,y⟩ := build_operator (O:=highSpectra k N d l) f
    (high_part b n r m a) (high_spectral_linear b n r m a)
  exact ⟨T,p,fun u => high_records b n r m a (y u)⟩

theorem upper_operators (p : 0≤B) (c : ℕ → ℝ) (a : 2≤k) (r : k+55≤J) :
    ∃ C : ℝ, 0<C ∧ ∃ j : ℕ, ∀ᶠ N : ℝ in atTop,
      ∀ {d : ℝ → ℝ} {l : ℝ}, SlowHeat.Parameters.Control J N B c d l →
      ∃ (T : Source →L[ℂ] Solution) (E : Source →L[ℂ] Source),
      ‖T‖≤C*Correction.loss j N ∧ ‖E‖≤highSize N ∧
      ∀ u, Records k N d (T u) (highState k N d u) ∧ HighError k N d l u (E u) := by
  obtain ⟨C,h,j,s⟩ := fullPrice_log p J k c
  refine ⟨C,h,j,?_⟩
  filter_upwards [s,high_operator p c a r,eventually_thin,eventually_ge_atTop 2] with N f e b n
  intro d l m
  obtain ⟨T,y,z⟩ := high_solution b n r m a f.1
  obtain ⟨E,q,i⟩ := e m
  exact ⟨T,E,y.trans f.2,q,fun u => ⟨z u,i u⟩⟩

end

end SpectralData

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SpectralData.second_split
#print axioms MigrationGeometry.Carrier.SpectralData.current_split
#print axioms MigrationGeometry.Carrier.SpectralData.quotient_split
#print axioms MigrationGeometry.Carrier.SpectralData.reconstruct
#print axioms MigrationGeometry.Carrier.SpectralData.spectrum_parity
#print axioms MigrationGeometry.Carrier.SpectralData.part_profile
#print axioms MigrationGeometry.Carrier.SpectralData.part_int
#print axioms MigrationGeometry.Carrier.SpectralData.size_slices
#print axioms MigrationGeometry.Carrier.SpectralData.fullPrice_log
#print axioms MigrationGeometry.Carrier.SpectralData.high_part_slices
#print axioms MigrationGeometry.Carrier.SpectralData.part_sweep
#print axioms MigrationGeometry.Carrier.SpectralData.high_part
#print axioms MigrationGeometry.Carrier.SpectralData.high_records
#print axioms MigrationGeometry.Carrier.SpectralData.high_spectral_linear
#print axioms MigrationGeometry.Carrier.SpectralData.spectral_linear
#print axioms MigrationGeometry.Carrier.SpectralData.build_operator
#print axioms MigrationGeometry.Carrier.SpectralData.high_solution
#print axioms MigrationGeometry.Carrier.SpectralData.upper_operators
