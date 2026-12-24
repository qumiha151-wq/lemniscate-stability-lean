import Migration.Carrier.SpectralData.FiveInputs

/-! # Exact interpretation of the five continuous data components in all three equations -/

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

structure Window (k : ℕ) (N : ℝ) (X : ℝ → ℝ) : Prop where
  cont : Continuous X
  pos : ∀ ξ, 0≤X ξ
  le : ∀ ξ, X ξ≤envelope k N ξ

theorem entire (k : ℕ) (N : ℝ) : Window k N (envelope k N) :=
  ⟨envelope_cont _ _,fun _ => (envelope_pos _ _ _).le,fun _ => le_rfl⟩

theorem upper_window (n : 1≤N) (k : ℕ) : Window k N (upperBand k N) :=
  ⟨(gate_cont _).mul (envelope_cont _ _),fun ξ => (upper_bound n k ξ).1,
   fun ξ => (upper_bound n k ξ).2.trans (high_le (envelope_pos _ _ _).le)⟩

theorem lower_window (n : 1≤N) (k : ℕ) : Window k N (lowerBand k N) := by
  refine ⟨(continuous_const.sub (gate_cont _)).mul (envelope_cont _ _),
    fun ξ => (lower_bound n k ξ).1,fun ξ => ?_⟩
  exact mul_le_of_le_one_left (envelope_pos _ _ _).le (sub_le_self _ (gate_range _ _).1)

theorem raw_joint (x : Continuous X) (u : Source) (i : Port) :
    Continuous (Function.uncurry (raw X u i)) :=
  (component_cont x u i).comp continuous_fst |>.eval continuous_snd

theorem Window.int (x : Window k N X) (n : 2≤N) (a : 2≤k) (u : Source) (i : Port) (q : ℝ) :
    Integrable (fun ξ => raw X u i ξ q) := by
  have y : Continuous (fun ξ => raw X u i ξ q) :=
    (raw_joint x.cont u i).comp (continuous_id.prodMk continuous_const)
  apply ((TimeAlgebra.weight_integrable n a (by decide : 1≤2)).const_mul ‖u‖).mono'
    y.aestronglyMeasurable
  refine Eventually.of_forall fun ξ => (raw_bound (x.pos ξ) u i q).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [TimeAlgebra.weight,pow_one,mul_comm]
  have g := (x.le ξ).trans (le_mul_of_one_le_right (envelope_pos _ _ _).le (μ_ge_one ξ))
  have b := mul_le_mul_of_nonneg_right (x.le ξ) (μ_pos ξ).le
  cases i <;> first | exact g | exact b

def physical (X : ℝ → ℝ) (u : Source) (i : Port) (t q : ℝ) :=
  TimeFourier.inverse (fun ξ => raw X u i ξ q) t

theorem raw_partition (u : Source) (k : ℕ) (N : ℝ) (i : Port) (ξ q : ℝ) :
    raw (envelope k N) u i ξ q = raw (upperBand k N) u i ξ q + raw (lowerBand k N) u i ξ q := by
  have e : Port.size (envelope k N) i ξ =
      Port.size (upperBand k N) i ξ+Port.size (lowerBand k N) i ξ := by
    cases i <;> simp only [Port.size,←add_mul,partition]
  rw [raw,raw,raw,readout,readout,readout,e,Complex.ofReal_add,add_mul]

theorem physical_partition (n : 2≤N) (a : 2≤k) (u : Source) (i : Port) (t q : ℝ) :
    physical (envelope k N) u i t q =
      physical (upperBand k N) u i t q + physical (lowerBand k N) u i t q := by
  have p : 1≤N := by linarith
  refine Eq.trans ?_ (inverse_add ((upper_window p k).int n a u i q)
    ((lower_window p k).int n a u i q) t)
  exact congrArg (fun f => TimeFourier.inverse f t) (funext fun ξ => raw_partition u k N i ξ q)

end

/-! ## Applying the instantaneous spatial weights to the physical components -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ} {D : ℝ → Split}
open BoundedContinuousFunction
variable {χ : ℝ → ℝ}
variable {u v : Source} {i : Port} {Y : ℝ → ℝ}

def assemble (δ q : ℝ) (f : Port → ℂ) : Row → ℂ
  | .G => (R δ q:ℂ)⁻¹*f .g₀+f .g₁
  | .J => f .j₀+(R δ q:ℂ)*f .j₁
  | .P => (R δ q:ℂ)*f .p

def force (X : ℝ → ℝ) (d : ℝ → ℝ) (u : Source) (i : Row) (t q : ℝ) :=
  assemble (d t) q (fun j => physical X u j t q) i

theorem load_assemble (e : 0<δ) (X : ℝ → ℝ) (u : Source) (i : Row) (η q : ℝ) :
    loadAt (encode X u) i η q δ = assemble δ q (fun j => raw X u j η q) i := by
  let D := encode X u η
  change ((weight δ).inverse D.pole).val i q+D.flat.val i q+
    (weight δ D.ramp).val i q = _
  rw [weight_apply,unweight_apply e]
  cases i
  · change _+_+(R δ q:ℂ)*0=_
    rw [mul_zero,add_zero]
    rfl
  · change (R δ q:ℂ)⁻¹*0+_+_=_
    rw [mul_zero,zero_add]
    rfl
  change (R δ q:ℂ)⁻¹*0+0+_=_
  rw [mul_zero,zero_add,zero_add]
  rfl

theorem Window.realize_force (x : Window k N X) (n : 2≤N) (a : 2≤k)
    (y : ∀ t, 0<d t) (u : Source) (i : Row) :
    realize d (loadAt (encode X u) i) = force X d u i := by
  funext t q
  simp only [realize,load_assemble (y t),force,physical]
  cases i
  · rw [show (fun η => assemble (d t) q (fun j => raw X u j η q) .G) =
      fun η => (R (d t) q:ℂ)⁻¹*raw X u .g₀ η q+raw X u .g₁ η q from rfl,
      inverse_add ((x.int n a u .g₀ q).const_mul _) (x.int n a u .g₁ q),inverse_scale]
    rfl
  · simp only [assemble,inverse_add (x.int n a u .j₀ q) ((x.int n a u .j₁ q).const_mul _),
      inverse_scale]
  simp only [assemble,inverse_scale]

theorem force_partition (n : 2≤N) (a : 2≤k) (d : ℝ → ℝ) (u : Source) (i : Row) (t q : ℝ) :
    force (envelope k N) d u i t q =
      force (upperBand k N) d u i t q+force (lowerBand k N) d u i t q := by
  cases i <;> simp only [force,assemble,physical_partition n a] <;> ring

end

/-! ## Linearity of the physical forcing with respect to the five original densities -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ} {D : ℝ → Split}
open BoundedContinuousFunction
variable {χ : ℝ → ℝ}
variable {u v : Source} {i : Port} {Y : ℝ → ℝ}

@[simp] theorem sample_add (u v : Signal σ) (ξ q : ℝ) :
    sample (u+v) ξ q = sample u ξ q+sample v ξ q := rfl

@[simp] theorem sample_smul (z : ℂ) (u : Signal σ) (ξ q : ℝ) :
    sample (z • u) ξ q = z*sample u ξ q := rfl

@[simp] theorem sample_zero (ξ q : ℝ) : sample (0:Signal σ) ξ q = 0 := rfl

theorem raw_add (X : ℝ → ℝ) (u v : Source) (i : Port) (ξ q : ℝ) :
    raw X (u+v) i ξ q = raw X u i ξ q+raw X v i ξ q := by
  simp only [raw,readout,Pi.add_apply,sample_add,mul_add]

theorem raw_smul (X : ℝ → ℝ) (z : ℂ) (u : Source) (i : Port) (ξ q : ℝ) :
    raw X (z • u) i ξ q = z*raw X u i ξ q := by
  simp only [raw,readout,Pi.smul_apply,sample_smul,mul_left_comm]

theorem Window.physical_add (x : Window k N X) (n : 2≤N) (a : 2≤k)
    (u v : Source) (i : Port) (t q : ℝ) :
    physical X (u+v) i t q=physical X u i t q+physical X v i t q := by
  simp only [physical,raw_add,inverse_add (x.int n a u i q) (x.int n a v i q)]

theorem physical_smul (X : ℝ → ℝ) (z : ℂ) (u : Source) (i : Port) (t q : ℝ) :
    physical X (z • u) i t q=z*physical X u i t q := by
  simp only [physical,raw_smul,inverse_scale]

theorem Window.force_add (x : Window k N X) (n : 2≤N) (a : 2≤k)
    (d : ℝ → ℝ) (u v : Source) (i : Row) (t q : ℝ) :
    force X d (u+v) i t q=force X d u i t q+force X d v i t q := by
  cases i <;> simp only [force,assemble,x.physical_add n a] <;> ring

theorem force_smul (X d : ℝ → ℝ) (z : ℂ) (u : Source) (i : Row) (t q : ℝ) :
    force X d (z • u) i t q=z*force X d u i t q := by
  cases i <;> simp only [force,assemble,physical_smul] <;> ring

end

end SpectralData

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SpectralData.Window.int
#print axioms MigrationGeometry.Carrier.SpectralData.physical_partition
#print axioms MigrationGeometry.Carrier.SpectralData.load_assemble
#print axioms MigrationGeometry.Carrier.SpectralData.Window.realize_force
#print axioms MigrationGeometry.Carrier.SpectralData.force_partition
#print axioms MigrationGeometry.Carrier.SpectralData.Window.force_add
#print axioms MigrationGeometry.Carrier.SpectralData.force_smul
