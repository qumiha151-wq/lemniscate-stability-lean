import Migration.Carrier.Center.CenterInverse

/-! # Two Fourier samples recover the missing translations after microscopic projection -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TwoModes

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

def X (l : ℤ) := cf 0 normalX l

def Y (l : ℤ) := cf 0 normalY l

theorem normalX_cell : SmoothCell normalX := by
  refine ⟨fun s => by rw [normalX,normalX,ty_period s],?_⟩
  have p : ContDiff ℝ ∞ ty := p_smooth.neg.div_const _
  exact (Complex.ofRealCLM.contDiff.comp p).neg

theorem normalY_cell : SmoothCell normalY := by
  refine ⟨fun s => by rw [normalY,normalY,tx_period s],?_⟩
  have p : ContDiff ℝ ∞ tx := (k_smooth.pow 2).div_const _
  exact Complex.ofRealCLM.contDiff.comp p

def wave (u v : ℂ) (s : ℝ) := u * normalX s + v * normalY s

theorem wave_cont (u v : ℂ) : Continuous (wave u v) :=
  (continuous_const.mul normalX_cell.smooth.continuous).add
    (continuous_const.mul normalY_cell.smooth.continuous)

theorem wave_cycle (u v : ℂ) : Cyclic (wave u v) := by
  intro s
  rw [wave,wave,normalX_cell.cyc s,normalY_cell.cyc s]

theorem wave_cf (u v : ℂ) (l : ℤ) : cf 0 (wave u v) l = u * X l + v * Y l := by
  unfold wave X Y
  rw [cf_add (f:=fun s => u * normalX s) (g:=fun s => v * normalY s)
    0 l (continuous_const.mul normalX_cell.smooth.continuous)
    (continuous_const.mul normalY_cell.smooth.continuous),cf_const_mul,cf_const_mul]

end

/-! ## The physical Gram identities enforce independence in every Fourier expansion -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

theorem zero_real {u v : ℝ} (h : ∀ s, translate u v s = 0) : u = 0 ∧ v = 0 := by
  have z (g : ℝ → ℝ) : moment g (translate u v) = 0 := by
    simp [moment,prim,h]
  have p := z ty
  have q := z tx
  rw [moment_translate ty_cont,mass_cross,mass_ty,mul_zero,add_zero] at p
  rw [moment_translate tx_cont,moment_comm tx ty,mass_cross,mass_tx,mul_zero,zero_add] at q
  exact ⟨neg_eq_zero.mp ((mul_eq_zero.mp p).resolve_right (by positivity)),
    (mul_eq_zero.mp q).resolve_right (by positivity)⟩

theorem zero_wave {u v : ℂ} (h : wave u v = 0) : u = 0 ∧ v = 0 := by
  have r (s) : translate u.re v.re s = 0 := by
    have t := congrArg Complex.re (congrFun h s)
    simp [wave,normalX,normalY] at t
    unfold translate
    linarith
  have i (s) : translate u.im v.im s = 0 := by
    have t := congrArg Complex.im (congrFun h s)
    simp [wave,normalX,normalY] at t
    unfold translate
    linarith
  exact ⟨Complex.ext (zero_real r).1 (zero_real i).1,Complex.ext (zero_real r).2 (zero_real i).2⟩

theorem independent {u v : ℂ} (h : ∀ l, u * X l + v * Y l = 0) : u = 0 ∧ v = 0 := by
  apply zero_wave
  refine unique_cf (cyclic_zero.mpr (wave_cycle _ _)) (wave_cont _ _)
    (fun _ => by simp) continuous_zero ?_
  intro l
  rw [wave_cf,h]
  simp [cf,avg]

end

/-! ## Two fixed Fourier samples recover all translation profiles -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

def determinant (m n : ℤ) : ℂ := X m * Y n - X n * Y m

theorem some_minor : ∃ m n, determinant m n ≠ 0 := by
  by_contra! h
  have z (m : ℤ) : X m = 0 := by
    refine (independent (u:=-Y m) (v:=X m) (fun n => ?_)).2
    rw [← h m n,determinant]
    ring
  have v := (independent (u:=1) (v:=0) (fun l => by simp [z])).1
  exact one_ne_zero v

structure Samples where
  left : ℤ
  right : ℤ
  rank : determinant left right ≠ 0

theorem samples_exist : Nonempty Samples := by
  obtain ⟨m,n,h⟩ := some_minor
  exact ⟨m,n,h⟩

namespace Samples
variable (S : Samples)

def dual (i : Bool) (l : ℤ) : ℂ :=
  (if i then -X l else Y l) / determinant S.left S.right

def coord (i : Bool) (f : ℤ → ℂ) : ℂ :=
  S.dual i S.right * f S.left - S.dual i S.left * f S.right

theorem retrieve (u v : ℂ) (i : Bool) :
    S.coord i (fun l => u * X l + v * Y l) = if i then v else u := by
  have h := S.rank
  cases i <;> simp only [coord,dual,Bool.false_eq_true,if_true,if_false] <;>
    field_simp <;> unfold determinant <;> ring

end Samples

end

/-! ## The removed coefficients consist entirely of zero eigenfunctions -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f h : ℤ → E}

variable [CompleteSpace E] (D : JacobiBasis 0)

def part (f : ℤ → E) := f - project0 D f

def amplitudes (f : ℤ → E) := analyze 0 D.F f - mask D.μ (analyze 0 D.F f)

omit [CompleteSpace E] in
theorem amplitude_zero (i : D.I) (h : D.μ i ≠ 0) (f : ℤ → E) : amplitudes D f i = 0 := by
  simp [amplitudes,mask,h]

theorem parts_sum (u : OrderSum wt j f) (l : ℤ) :
    HasSum (fun i => cf 0 (D.F i) l • amplitudes D f i) (part D f l) := by
  have z := (D.system.analysis (by simp) u).2.1
  have w := (mask_bound (μ:=D.μ) (fun i => (eig_pos (D.μ i)).le) z).1
  have p : HasSum (fun i => cf 0 (D.F i) l • analyze 0 D.F f i) (f l) := by
    have e := (D.system.synthesis (by simp) z).1 l
    exact (congrFun (D.synth_analyze (by simp) u) l) ▸ e.hasSum
  apply (p.sub ((D.system.synthesis (by simp) w).1 l).hasSum).congr_fun
  intro i
  simp only [amplitudes,Pi.sub_apply,smul_sub]

theorem basis_wave (i : D.I) (h : D.μ i = 0) :
    ∃ u v : ℂ, ∀ l, cf 0 (D.F i) l = u*X l + v*Y l := by
  have w := D.eigen i
  rw [h] at w
  exact translation_rows (zero_translation w)

end

/-! ## Read the two amplitudes directly in the Banach-valued time space -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f h : ℤ → E}

variable [CompleteSpace E] (D : JacobiBasis 0)

namespace Samples
variable (S : Samples)

def read (i : Bool) (f : ℤ → E) :=
  S.dual i S.right • f S.left - S.dual i S.left • f S.right

def channel (i : Bool) (f : ℤ → E) := S.read i (part D f)

theorem channel_sum (u : OrderSum wt j f) (i : Bool) :
    HasSum (fun m => S.coord i (cf 0 (D.F m)) • amplitudes D f m) (S.channel D i f) := by
  apply (((parts_sum D u S.left).const_smul (S.dual i S.right)).sub
    ((parts_sum D u S.right).const_smul (S.dual i S.left))).congr_fun
  intro m
  simp only [coord,sub_smul,mul_smul]

theorem recover (u : OrderSum wt j f) (l : ℤ) :
    X l • S.channel D false f + Y l • S.channel D true f = part D f l := by
  apply HasSum.unique _ (parts_sum D u l)
  apply (((S.channel_sum D u false).const_smul (X l)).add
    ((S.channel_sum D u true).const_smul (Y l))).congr_fun
  intro m
  by_cases z : D.μ m = 0
  · obtain ⟨a,b,e⟩ := basis_wave D m z
    rw [show cf 0 (D.F m) = _ from funext e,S.retrieve,S.retrieve]
    simp only [Bool.false_eq_true,if_true,if_false,smul_smul,← add_smul]
    exact congrArg (· • amplitudes D f m) (by ring)
  simp [amplitude_zero D m z]

theorem split (u : OrderSum wt j f) (l : ℤ) :
    X l • S.channel D false f + Y l • S.channel D true f + project0 D f l = f l := by
  rw [S.recover D u,part,Pi.sub_apply,sub_add_cancel]

end Samples

end

/-! ## Uniform amplitude bounds do not require an eigenvalue count -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f h : ℤ → E}

variable [CompleteSpace E] (D : JacobiBasis 0)

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem single_bound (s : OrderSum wt j f) (n : ℤ) :
    ‖f n‖ ≤ orderNorm wt j f := by
  apply (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (wt_one n) (n:=j))).trans
  exact s.le_tsum n (fun i _ => mul_nonneg (pow_pos (wt_pos i) j).le (norm_nonneg _))

theorem part_bound (u : OrderSum wt j f) :
    OrderSum wt j (part D f) ∧
    orderNorm wt j (part D f) ≤ (1+2*cellCost jacU jacV j^2)*orderNorm wt j f := by
  obtain ⟨s,w⟩ := project0_bound D u
  obtain ⟨e,t⟩ := order_sub (fun n => (wt_pos n).le) u s
  rw [add_mul,one_mul]
  exact ⟨e,t.trans (add_le_add le_rfl w)⟩

namespace Samples
variable (S : Samples)

def size (i : Bool) (j : ℕ) :=
  (‖S.dual i S.right‖ + ‖S.dual i S.left‖) * (1+2*cellCost jacU jacV j^2)

theorem size_nn (i : Bool) (j : ℕ) : 0 ≤ S.size i j := by
  unfold size
  positivity

theorem channel_bound (u : OrderSum wt j f) (i : Bool) :
    ‖S.channel D i f‖ ≤ S.size i j * orderNorm wt j f := by
  obtain ⟨t,q⟩ := part_bound D u
  unfold channel read size
  apply (norm_sub_le ..).trans
  rw [norm_smul,norm_smul,mul_assoc,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ((single_bound t _).trans q) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left ((single_bound t _).trans q) (norm_nonneg _))

end Samples

end

end TwoModes

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TwoModes.normalX_cell
#print axioms MigrationGeometry.Carrier.TwoModes.normalY_cell
#print axioms MigrationGeometry.Carrier.TwoModes.wave_cf
#print axioms MigrationGeometry.Carrier.TwoModes.zero_real
#print axioms MigrationGeometry.Carrier.TwoModes.zero_wave
#print axioms MigrationGeometry.Carrier.TwoModes.independent
#print axioms MigrationGeometry.Carrier.TwoModes.some_minor
#print axioms MigrationGeometry.Carrier.TwoModes.Samples.retrieve
#print axioms MigrationGeometry.Carrier.TwoModes.amplitude_zero
#print axioms MigrationGeometry.Carrier.TwoModes.parts_sum
#print axioms MigrationGeometry.Carrier.TwoModes.basis_wave
#print axioms MigrationGeometry.Carrier.TwoModes.Samples.channel_sum
#print axioms MigrationGeometry.Carrier.TwoModes.Samples.recover
#print axioms MigrationGeometry.Carrier.TwoModes.Samples.split
#print axioms MigrationGeometry.Carrier.TwoModes.single_bound
#print axioms MigrationGeometry.Carrier.TwoModes.part_bound
#print axioms MigrationGeometry.Carrier.TwoModes.Samples.channel_bound
