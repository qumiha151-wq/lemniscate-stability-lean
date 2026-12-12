import Migration.QuarterLaurent

/-! A bound on a joint Laurent polynomial that first takes the temporal
supremum separately at each spatial frequency. Quantization of the
mean-zero primitive is charged before the final convolution. -/

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.Laurent
open PhysicalModes
set_option maxHeartbeats 800000

def mass (p : Series) : ℝ := p.sum fun _ z => ‖z‖

def peak (p : Series) (n : ℤ) : ℝ :=
  p.sum fun k z => if n=k.2 then ‖z‖ else 0

theorem peak_hasSum (p : Series) : HasSum (peak p) (mass p) := by
  exact hasSum_sum (s:=p.support)
    (f:=fun k n => if n=k.2 then ‖p k‖ else 0)
    (a:=fun k => ‖p k‖) fun k _ => hasSum_ite_eq _ _

theorem coeff_le_peak (p : Series) (u : ℝ) (n : ℤ) :
    ‖coeff (value p u) n‖ ≤ peak p n := by
  rw [coeff_value]
  unfold peak Finsupp.sum
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro k _
  by_cases e : n=k.2 <;> simp [e,Field.norm_wave]

theorem mass_nonneg (p : Series) : 0≤mass p :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem mass_add (p q : Series) : mass (p+q) ≤ mass p + mass q := by
  unfold mass
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_add _ (by simp),
    Finsupp.sum_of_support_subset p (Finset.subset_union_left (s₂:=q.support)) _ (by simp),
    Finsupp.sum_of_support_subset q (Finset.subset_union_right (s₁:=p.support)) _ (by simp),
    ←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => norm_add_le .. 

private theorem mass_sum {α : Type} (s : Finset α) (f : α → Series) :
    mass (∑ k ∈ s, f k) ≤ ∑ k ∈ s, mass (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (mass_add _ _).trans (add_le_add le_rfl ih)

theorem mass_convolve (p q : Series) : mass (convolve p q) ≤ mass p * mass q := by
  change _ ≤ (p.sum fun _ z => ‖z‖) * (q.sum fun _ z => ‖z‖)
  rw [Finsupp.sum_mul]
  unfold convolve Finsupp.sum
  apply (mass_sum ..).trans
  apply Finset.sum_le_sum
  intro k _
  dsimp only
  rw [Finset.mul_sum]
  apply (mass_sum ..).trans
  apply Finset.sum_le_sum
  intro l _
  rw [mass,Finsupp.sum_single_index (by simp),norm_mul]

def cost (z : ℂ) : ℝ := |z.re| + |z.im| - min |z.re| |z.im| / 2

def majorant (p : Series) : ℝ := p.sum fun _ z => cost z

theorem norm_le_cost (z : ℂ) : ‖z‖ ≤ cost z := by
  have eqn : ‖z‖^2 = |z.re|^2 + |z.im|^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,sq_abs,sq_abs]
    ring
  unfold cost
  rcases le_total |z.re| |z.im| with e|e
  · rw [min_eq_left e]
    apply le_of_sq_le_sq _ (by linarith only [e,abs_nonneg z.re])
    nlinarith only [eqn,mul_le_mul_of_nonneg_left e (abs_nonneg z.re),sq_nonneg |z.re|]
  · rw [min_eq_right e]
    apply le_of_sq_le_sq _ (by linarith only [e,abs_nonneg z.im])
    nlinarith only [eqn,mul_le_mul_of_nonneg_left e (abs_nonneg z.im),sq_nonneg |z.im|]

theorem mass_le_majorant (p : Series) : mass p ≤ majorant p :=
  Finset.sum_le_sum fun _ _ => norm_le_cost _

def quantize (B : ℝ) (z : ℂ) : ℂ :=
  ⟨(⌊B*z.re⌋:ℝ)/B, (⌊B*z.im⌋:ℝ)/B⟩

def rounded (B : ℝ) (p : Series) : Series :=
  Finsupp.mapRange (quantize B) (by simp [quantize]; rfl) p

private theorem floor_error {B : ℝ} (pos : 0<B) (x : ℝ) :
    |x-(⌊B*x⌋:ℝ)/B| ≤ 1/B := by
  have eqn : x-(⌊B*x⌋:ℝ)/B = (B*x-(⌊B*x⌋:ℝ))/B := by field_simp
  rw [eqn,abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Int.floor_le _)) pos.le)]
  exact div_le_div_of_nonneg_right (by linarith only [Int.lt_floor_add_one (B*x)]) pos.le

theorem quantize_error {B : ℝ} (pos : 0<B) (z : ℂ) : ‖z-quantize B z‖ ≤ 2/B := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im]
  change |z.re-(⌊B*z.re⌋:ℝ)/B| + |z.im-(⌊B*z.im⌋:ℝ)/B| ≤ 2/B
  apply (add_le_add (floor_error pos z.re) (floor_error pos z.im)).trans_eq
  ring

theorem mass_roundoff {B : ℝ} (pos : 0<B) (p : Series) :
    mass (p-rounded B p) ≤ (p.support.card:ℝ)*(2/B) := by
  have hs : (p-rounded B p).support ⊆ p.support := by
    intro k
    contrapose!
    simp only [Finsupp.notMem_support_iff,Finsupp.sub_apply,rounded,Finsupp.mapRange_apply]
    intro e
    rw [e]
    simp [quantize]
    rfl
  rw [mass,Finsupp.sum_of_support_subset _ hs _ (by simp)]
  apply le_trans (b:=∑ _k ∈ p.support, 2/B)
  · exact Finset.sum_le_sum fun k _ => quantize_error pos (p k)
  · simp

end MigrationGeometry.RestartDuhamel.Laurent
#print axioms MigrationGeometry.RestartDuhamel.Laurent.peak_hasSum
#print axioms MigrationGeometry.RestartDuhamel.Laurent.mass_convolve
#print axioms MigrationGeometry.RestartDuhamel.Laurent.mass_roundoff
