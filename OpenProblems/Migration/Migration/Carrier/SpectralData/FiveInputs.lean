import Migration.Carrier.SpectralData.FrequencySpace

/-! # Continuous five-component sources and exact high and low frequency windows -/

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

inductive Port where
  | g₀ | g₁ | j₀ | j₁ | p
  deriving Fintype, DecidableEq

def Port.sign : Port → ℂ
  | .j₀ | .j₁ => -1
  | _ => 1

def Port.size (X : ℝ → ℝ) : Port → ℝ → ℝ
  | .g₁ | .j₁ => fun ξ => X ξ*μ ξ
  | _ => X

abbrev Source := (i : Port) → Signal i.sign

def raw (X : ℝ → ℝ) (u : Source) (i : Port) := readout (Port.size X i) (u i)

def sectionBC (U : Signal σ) (ξ : ℝ) : BC :=
  ofNormedAddCommGroup (sample U ξ)
    ((sample_cont U).comp (continuous_const.prodMk continuous_id)) ‖U‖ (sample_le U ξ)

def component (X : ℝ → ℝ) (u : Source) (i : Port) (ξ : ℝ) : BC :=
  (Port.size X i ξ:ℂ) • sectionBC (u i) ξ

theorem component_eval (X : ℝ → ℝ) (u : Source) (i : Port) (ξ q : ℝ) :
    component X u i ξ q=raw X u i ξ q := rfl

theorem raw_parity (X : ℝ → ℝ) (u : Source) (i : Port) (ξ : ℝ) :
    Parity i.sign (raw X u i ξ) := by
  constructor
  · intro q
    simp only [raw,readout,(sample_parity (u i) ξ).per q]
  intro q
  rw [raw,readout,readout,(sample_parity (u i) ξ).flip q,mul_left_comm]

theorem size_cont (x : Continuous X) (i : Port) : Continuous (Port.size X i) := by
  cases i <;> first | exact x | exact x.mul μ_continuous

theorem component_cont (x : Continuous X) (u : Source) (i : Port) :
    Continuous (component X u i) := by
  refine section_norm _ (fun ξ => (raw_parity _ _ _ ξ).per) ?_
  exact (Complex.continuous_ofReal.comp ((size_cont x i).comp continuous_fst)).mul
    (sample_cont (u i))

theorem size_nonneg (x : 0≤X ξ) (i : Port) : 0≤Port.size X i ξ := by
  cases i <;> first | exact x | exact mul_nonneg x (μ_pos _).le

theorem raw_bound (x : 0≤X ξ) (u : Source) (i : Port) (q : ℝ) :
    ‖component X u i ξ q‖ ≤ ‖u‖*Port.size X i ξ := by
  have f := size_nonneg x i
  rw [component_eval,raw,readout,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg f,mul_comm]
  exact mul_le_mul_of_nonneg_right ((sample_le _ _ _).trans (norm_le_pi_norm u i)) f

end

/-! ## Interpretation of a continuous five-tuple as the actual pole, flat and ramp inputs -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ} {D : ℝ → Split}
open BoundedContinuousFunction
variable {χ : ℝ → ℝ}

theorem zero_parity (σ : ℂ) : Parity σ (⇑(0:BC)) :=
  ⟨fun _ => rfl,fun _ => (mul_zero _).symm⟩

def encode (X : ℝ → ℝ) (u : Source) (ξ : ℝ) : Split where
  pole := ⟨fun i => match i with
    | .G => component X u .g₀ ξ
    | _ => 0,by
      intro i
      cases i
      · exact raw_parity X u .g₀ ξ
      · exact zero_parity _
      exact zero_parity _⟩
  flat := ⟨fun i => match i with
    | .G => component X u .g₁ ξ
    | .J => component X u .j₀ ξ
    | .P => 0,by
      intro i
      cases i
      · exact raw_parity X u .g₁ ξ
      · exact raw_parity X u .j₀ ξ
      exact zero_parity _⟩
  ramp := ⟨fun i => match i with
    | .G => 0
    | .J => component X u .j₁ ξ
    | .P => component X u .p ξ,by
      intro i
      cases i
      · exact zero_parity _
      · exact raw_parity X u .j₁ ξ
      exact raw_parity X u .p ξ⟩

theorem encode_five (x : 0≤X ξ) (u : Source) :
    (encode X u ξ).Five (μ ξ) (‖u‖*X ξ) := by
  refine ⟨mul_nonneg (norm_nonneg _) x,raw_bound x u .g₀,?_,raw_bound x u .j₀,?_,
    raw_bound x u .p,rfl,rfl,rfl,rfl⟩
  · intro q
    rw [mul_assoc]
    exact raw_bound x u .g₁ q
  intro q
  rw [mul_assoc]
  exact raw_bound x u .j₁ q

theorem encode_lines (x : Continuous X) (p : ∀ ξ, 0≤X ξ) (u : Source) :
    Lines (encode X u) (fun ξ => ‖u‖*X ξ) := by
  refine ⟨?_,?_,?_,fun ξ => encode_five (p ξ) u⟩
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    cases i
    · exact component_cont x u .g₀
    · exact continuous_const
    exact continuous_const
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    cases i
    · exact component_cont x u .g₁
    · exact component_cont x u .j₀
    exact continuous_const
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  cases i
  · exact continuous_const
  · exact component_cont x u .j₁
  exact component_cont x u .p

theorem encode_data (u : Source) (k : ℕ) (N : ℝ) :
    Lines (encode (envelope k N) u) (fun ξ => ‖u‖*envelope k N ξ) :=
  encode_lines (envelope_cont _ _) (fun _ => (envelope_pos _ _ _).le) u

end

/-! ## A continuous frequency partition with no loss in either input bound -/

section
open MigrationGeometry.Density TimeFourier TimeSynthesis MovingDensity
variable {N A B K t q ξ η δ l : ℝ} {k J ℓ : ℕ} {σ : ℂ}
variable {c : ℕ → ℝ} {d X : ℝ → ℝ}
variable {U V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℝ → ℂ} {D : ℝ → Split}
open BoundedContinuousFunction
variable {χ : ℝ → ℝ}

def gate (N ξ : ℝ) := min 1 (max 0 (|ξ|/cutoff N-1))
def upperBand (k : ℕ) (N ξ : ℝ) := gate N ξ*envelope k N ξ
def lowerBand (k : ℕ) (N ξ : ℝ) := (1-gate N ξ)*envelope k N ξ
def low (N : ℝ) (X : ℝ → ℝ) (ξ : ℝ) := if |ξ|≤2*cutoff N then X ξ else 0

theorem gate_cont (N : ℝ) : Continuous (gate N) := by unfold gate; fun_prop

theorem gate_range (N ξ : ℝ) : 0≤gate N ξ ∧ gate N ξ≤1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem gate_left (n : 1≤N) (e : |ξ|≤cutoff N) : gate N ξ=0 := by
  have a := sub_nonpos.mpr ((div_le_one (cutoff_pos n)).mpr e)
  exact (congrArg (min (1:ℝ)) (max_eq_left a)).trans (min_eq_right zero_le_one)

theorem gate_right (n : 1≤N) (e : 2*cutoff N≤|ξ|) : gate N ξ=1 := by
  apply min_eq_left
  exact le_max_of_le_right (by linarith [(le_div_iff₀ (cutoff_pos n)).mpr e])

theorem upper_bound (n : 1≤N) (k : ℕ) (ξ : ℝ) :
    0≤upperBand k N ξ ∧ upperBand k N ξ≤high N (envelope k N) ξ := by
  have z := (envelope_pos k N ξ).le
  refine ⟨mul_nonneg (gate_range _ _).1 z,?_⟩
  unfold high upperBand
  split
  · exact mul_le_of_le_one_left z (gate_range _ _).2
  next e => rw [gate_left n (le_of_not_ge e),zero_mul]

theorem lower_bound (n : 1≤N) (k : ℕ) (ξ : ℝ) :
    0≤lowerBand k N ξ ∧ lowerBand k N ξ≤low N (envelope k N) ξ := by
  have z := (envelope_pos k N ξ).le
  refine ⟨mul_nonneg (sub_nonneg.mpr (gate_range _ _).2) z,?_⟩
  unfold low lowerBand
  split
  · exact mul_le_of_le_one_left z (sub_le_self _ (gate_range _ _).1)
  next e => rw [gate_right n (le_of_not_ge e),sub_self,zero_mul]

theorem partition (k : ℕ) (N ξ : ℝ) :
    upperBand k N ξ+lowerBand k N ξ=envelope k N ξ := by
  unfold upperBand lowerBand
  ring

theorem widen_lines {Y : ℝ → ℝ} (a : Lines D X) (p : ∀ ξ, X ξ≤Y ξ) : Lines D Y := by
  refine ⟨a.pole,a.flat,a.ramp,fun ξ => ?_⟩
  have h := a.five ξ
  have i := p ξ
  have j := mul_le_mul_of_nonneg_right i (μ_pos ξ).le
  exact ⟨h.pos.trans i,fun q => (h.G₀ q).trans i,fun q => (h.G₁ q).trans j,
    fun q => (h.J₀ q).trans i,fun q => (h.J₁ q).trans j,fun q => (h.P₁ q).trans i,
    h.noG,h.noJ,h.noP,h.flatP⟩

theorem upper_lines (n : 1≤N) (k : ℕ) (u : Source) :
    Lines (encode (upperBand k N) u) (fun ξ => ‖u‖*high N (envelope k N) ξ) :=
  widen_lines (encode_lines ((gate_cont N).mul (envelope_cont _ _))
    (fun ξ => (upper_bound n k ξ).1) u) fun ξ =>
      mul_le_mul_of_nonneg_left (upper_bound n k ξ).2 (norm_nonneg u)

theorem lower_lines (n : 1≤N) (k : ℕ) (u : Source) :
    Lines (encode (lowerBand k N) u) (fun ξ => ‖u‖*low N (envelope k N) ξ) :=
  widen_lines (encode_lines ((continuous_const.sub (gate_cont N)).mul (envelope_cont _ _))
    (fun ξ => (lower_bound n k ξ).1) u) fun ξ =>
      mul_le_mul_of_nonneg_left (lower_bound n k ξ).2 (norm_nonneg u)

end

end SpectralData

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SpectralData.raw_parity
#print axioms MigrationGeometry.Carrier.SpectralData.component_cont
#print axioms MigrationGeometry.Carrier.SpectralData.raw_bound
#print axioms MigrationGeometry.Carrier.SpectralData.encode_five
#print axioms MigrationGeometry.Carrier.SpectralData.encode_lines
#print axioms MigrationGeometry.Carrier.SpectralData.encode_data
#print axioms MigrationGeometry.Carrier.SpectralData.partition
#print axioms MigrationGeometry.Carrier.SpectralData.upper_bound
#print axioms MigrationGeometry.Carrier.SpectralData.lower_bound
#print axioms MigrationGeometry.Carrier.SpectralData.upper_lines
#print axioms MigrationGeometry.Carrier.SpectralData.lower_lines
