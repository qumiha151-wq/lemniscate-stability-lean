import Migration.Carrier.MovingDensity.WeightFactors

/-! # All five weighted inputs and seven normalized outputs of the moving resolvent -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingDensity

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {g : Data} {n : ℕ}
variable {A B k : ℝ} {i j : ℕ} {y : ℝ → State} {z : ℝ → Data}
variable {a b : ℝ} {g₁ g₂ : ℝ → ℂ}

structure Split where
  pole : Data
  flat : Data
  ramp : Data

namespace Split

variable {D : Split}

def load (D : Split) (d : ℝ) : Data :=
  (weight d).inverse D.pole + D.flat + weight d D.ramp

def curve (D : Split) (d : ℝ) (t : ℝ) := D.load (d*exp t)

theorem smooth (D : Split) (p : 0<d) : ContDiffAt ℝ ∞ (D.curve d) 0 :=
  ((apply_smooth (unweight_smooth p) (contDiffAt_const (c:=D.pole))).add
    (contDiffAt_const (c:=D.flat))).add
      (apply_smooth (weight_smooth d).contDiffAt (contDiffAt_const (c:=D.ramp)))

theorem eval (D : Split) (p : 0<d) (t : ℝ) (i : Row) (x : ℝ) :
    (D.curve d t).val i x =
      (factor |sin x| d t)⁻¹*D.pole.val i x+D.flat.val i x+factor |sin x| d t*D.ramp.val i x := by
  change ((weight (d*exp t)).inverse D.pole).val i x + D.flat.val i x +
    (weight (d*exp t) D.ramp).val i x = _
  rw [unweight_apply (by positivity),weight_apply]
  rfl

def Fits (D : Split) (d μ N : ℝ) : Prop :=
  0≤N ∧ ∀ i x, (R d x)⁻¹*‖D.pole.val i x‖+‖D.flat.val i x‖+
    R d x*‖D.ramp.val i x‖≤N*W d μ i x

structure Five (D : Split) (μ N : ℝ) : Prop where
  pos : 0≤N
  G₀ : ∀ x, ‖D.pole.val .G x‖≤N
  G₁ : ∀ x, ‖D.flat.val .G x‖≤N*μ
  J₀ : ∀ x, ‖D.flat.val .J x‖≤N
  J₁ : ∀ x, ‖D.ramp.val .J x‖≤N*μ
  P₁ : ∀ x, ‖D.ramp.val .P x‖≤N
  noG : D.ramp.val .G=0
  noJ : D.pole.val .J=0
  noP : D.pole.val .P=0
  flatP : D.flat.val .P=0

theorem Five.fits (h : D.Five μ N) (p : 0<d) : D.Fits d μ N := by
  refine ⟨h.pos,fun i x => ?_⟩
  have r := Rpos p x
  cases i
  · rw [h.noG,W]
    simp only [show (0:BC) x=0 from rfl,norm_zero,mul_zero,add_zero,one_div]
    linarith [mul_le_mul_of_nonneg_left (h.G₀ x) (inv_nonneg.mpr r.le),h.G₁ x]
  · rw [h.noJ,W]
    simp only [show (0:BC) x=0 from rfl,norm_zero,mul_zero,zero_add]
    linarith [mul_le_mul_of_nonneg_left (h.J₁ x) r.le,h.J₀ x]
  · rw [h.noP,h.flatP,W]
    simp only [show (0:BC) x=0 from rfl,norm_zero,mul_zero,zero_add]
    linarith [mul_le_mul_of_nonneg_left (h.P₁ x) r.le]

theorem Fits.control (h : D.Fits d μ N) (p : 0<d) (i : Row) (x : ℝ) :
    Control (fun t => (D.curve d t).val i x) (N*W d μ i x) 16 := by
  simp only [D.eval p]
  have l := (reciprocal_control (abs_nonneg (sin x)) p).mul
    (Control.const (D.pole.val i x) (le_refl 0))
  have v := (factor_control (abs_nonneg (sin x)) p.le).mul
    (Control.const (D.ramp.val i x) (le_refl 0))
  rw [add_zero] at l v
  exact ((l.add (Control.const _ (by norm_num))).add
    (v.mono le_rfl (by norm_num))).mono (h.2 i x) le_rfl

theorem Fits.input (h : D.Fits d μ N) (p : 0<d) (n : ℕ) :
    Input d μ (iteratedDeriv n (D.curve d) 0) (major N 16 n) := by
  refine ⟨major_nonneg h.1 (by norm_num) _,fun i x => ?_⟩
  rw [←data_jet (D.smooth p),major,mul_assoc]
  exact (h.control p i x).bound n

end Split

end

/-! ## A single factorial bound for the solution and its individual coordinate traces -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {g : Data} {n : ℕ}
variable {A B k : ℝ} {i j : ℕ} {y : ℝ → State} {z : ℝ → Data}
variable {a b : ℝ} {g₁ g₂ : ℝ → ℂ}
variable {D : Split}

def inverseRate (d : ℝ) := 16*loss d

theorem Params.large (a : Params d w) : 4≤loss d := by
  have e := Peaks.cost_ge a.pos a.small
  unfold loss
  nlinarith [Phase.height_large]

structure Symbol (d μ : ℝ) (y : ℝ → State) (N B : ℝ) : Prop where
  pos : 0≤N
  rate : 0≤B
  smooth : ContDiffAt ℝ ∞ y 0
  bound : ∀ n, Output d μ (iteratedDeriv n y 0) (major N B n)

theorem Split.Fits.symbol (h : D.Fits d μ N) (a : Params d w)
    (m : 0<μ) (l : μ^2=1+|w.im|) :
    Symbol d μ (response d w (D.curve d)) (loss d*N) (inverseRate d) := by
  have c : 0≤loss d := zero_le_one.trans a.loss_ge
  refine ⟨mul_nonneg c h.1,by unfold inverseRate; positivity,
    a.response_smooth (D.smooth a.pos),fun n => ?_⟩
  exact a.log_bound m l h.1 (by norm_num : (0:ℝ)≤16)
    (by unfold inverseRate; linarith [a.large]) le_rfl (D.smooth a.pos)
      (fun j _ => h.input a.pos j)

/-- The individual factors multiplying the unscaled size of a solution.
The turn value uses the b component at zero and is listed separately. -/
def amplitude (d μ x : ℝ) : Slot → ℝ
  | .y => 1/μ
  | .z => 1
  | .zq => W d μ .G x
  | .b => 1/R d x
  | .r => W d μ .J x/R d x^2
  | .current => W d μ .J x
  | .bq | .source => 0

theorem Caps.scale (a : Caps d μ s K x) (p : 0<d) (m : 0<μ) (i : Slot)
    (j : i≠.bq) (k : i≠.source) : ‖s.val i x‖≤K*amplitude d μ x i := by
  cases i <;> simp only [amplitude]
  · rw [←mul_div_assoc,mul_one,le_div_iff₀ m,mul_comm]
    exact a.y
  · simpa using a.z
  · exact a.zq
  · rw [←mul_div_assoc,mul_one,le_div_iff₀ (Rpos p x),mul_comm]
    exact a.b
  · contradiction
  · rw [←mul_div_assoc,le_div_iff₀ (pow_pos (Rpos p x) _),mul_comm]
    exact a.r
  · exact a.current
  · contradiction

theorem Symbol.readout (a : Symbol d μ y N B) (p : 0<d) (m : 0<μ)
    (i : Slot) (x : ℝ) (j : i≠.bq) (k : i≠.source) :
    Control (fun t => (y t).val i x) (N*amplitude d μ x i) B := by
  have b (n : ℕ) := ((a.bound n).caps p m x).scale p m i j k
  refine ⟨?_,a.rate,map_smooth (readState i x) a.smooth,fun n => ?_⟩
  · have z := (norm_nonneg _).trans (b 0)
    simpa [major] using z
  · rw [state_jet a.smooth,major,←mul_assoc]
    exact b n

theorem Symbol.turn (a : Symbol d μ y N B) (p : 0<d) (m : 0<μ) :
    Control (fun t => (y t).val .b 0) (N/(1/μ+d)) B := by
  have e : 0<1/μ+d := by positivity
  refine ⟨div_nonneg a.pos e.le,a.rate,map_smooth (readState .b 0) a.smooth,
    fun n => ?_⟩
  rw [state_jet a.smooth,major,←mul_div_assoc,le_div_iff₀ e,mul_comm]
  exact ((a.bound n).caps p m 0).turn

end

/-! ## Simultaneous input and output normalization, including the actual quotient at the turns -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {g : Data} {n : ℕ}
variable {A B k : ℝ} {i j : ℕ} {y : ℝ → State} {z : ℝ → Data}
variable {a b : ℝ} {g₁ g₂ : ℝ → ℂ}
variable {D : Split}

def rayR (d x : ℝ) := factor |sin x| d
def rayJ (d μ x : ℝ) := factor (1+μ*|sin x|) (μ*d)
def rayTurn (d μ : ℝ) := factor (1/μ) d

theorem rayJ_eq (d μ x t : ℝ) : rayJ d μ x t = (1:ℂ)+μ*rayR d x t := by
  unfold rayJ rayR factor
  push_cast
  ring

theorem rayR_control (p : 0<d) (x : ℝ) :
    Control (rayR d x) (R d x) 1 := factor_control (abs_nonneg _) p.le

theorem rayJ_inv (p : 0<d) (m : 0<μ) (x : ℝ) :
    Control (fun t => (rayJ d μ x t)⁻¹) (W d μ .J x)⁻¹ 16 := by
  have e : W d μ .J x=1+μ*|sin x|+μ*d := by simp only [W,R]; ring
  rw [e]
  exact reciprocal_control (by positivity) (mul_pos m p)

structure Normalized (d μ : ℝ) (y : ℝ → State) (N B : ℝ) : Prop where
  height : ∀ x, Control (fun t => (μ:ℂ)*(y t).val .y x) N B
  slope : ∀ x, Control (fun t => (y t).val .z x) N B
  second : ∀ x, Control (fun t => rayR d x t*(rayJ d μ x t)⁻¹*(y t).val .zq x) N B
  density : ∀ x, Control (fun t => rayR d x t*(y t).val .b x) N B
  current : ∀ x, Control (fun t => (rayJ d μ x t)⁻¹*(y t).val .current x) N B
  turn : Control (fun t => rayTurn d μ t*(y t).val .b 0) N B
  quotient : ∀ x, Control (fun t =>
    rayR d x t*rayR d x t*(rayJ d μ x t)⁻¹*(y t).val .r x) N B

theorem Symbol.normalized (a : Symbol d μ y N B) (p : 0<d) (m : 0<μ) :
    Normalized d μ y N (B+18) := by
  have b (x : ℝ) := (Rpos p x).ne'
  have g (x : ℝ) := (Wpos p m .J x).ne'
  have f (x : ℝ) := rayR_control p x
  have j (x : ℝ) := rayJ_inv p m x
  have r := a.readout p m
  constructor
  · intro x
    apply ((Control.const (μ:ℂ) (le_refl 0)).mul
      (r .y x (by decide) (by decide))).mono _ (by linarith)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos m,amplitude]
    exact le_of_eq (by field_simp)
  · intro x
    apply (r .z x (by decide) (by decide)).mono _ (by linarith)
    simp [amplitude]
  · intro x
    apply (((f x).mul (j x)).mul (r .zq x (by decide) (by decide))).mono _ (by linarith)
    have h : R d x * W d μ .G x=W d μ .J x := by
      simp only [W]
      have := b x
      field_simp
      ring
    rw [amplitude]
    apply le_of_eq
    have := g x
    field_simp
    linear_combination N*h
  · intro x
    apply ((f x).mul (r .b x (by decide) (by decide))).mono _ (by linarith)
    rw [amplitude]
    have := b x
    exact le_of_eq (by field_simp)
  · intro x
    apply ((j x).mul (r .current x (by decide) (by decide))).mono _ (by linarith)
    rw [amplitude]
    have := g x
    exact le_of_eq (by field_simp)
  · apply ((factor_control (by positivity : 0≤1/μ) p.le).mul (a.turn p m)).mono _
      (by linarith)
    have : 0<1/μ+d := by positivity
    exact le_of_eq (by field_simp)
  · intro x
    apply ((((f x).mul (f x)).mul (j x)).mul (r .r x (by decide) (by decide))).mono _
      (by linarith)
    rw [amplitude]
    have v := b x
    have w := g x
    exact le_of_eq (by field_simp)

theorem Split.Five.normalized (h : D.Five μ N) (a : Params d w)
    (m : 0<μ) (l : μ^2=1+|w.im|) :
    Normalized d μ (response d w (D.curve d)) (loss d*N) (inverseRate d+18) :=
  ((h.fits a.pos).symbol a m l).normalized a.pos m

end

end MovingDensity

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingDensity.Split.Five.fits
#print axioms MigrationGeometry.Carrier.MovingDensity.Split.Fits.input
#print axioms MigrationGeometry.Carrier.MovingDensity.Split.Fits.symbol
#print axioms MigrationGeometry.Carrier.MovingDensity.Symbol.readout
#print axioms MigrationGeometry.Carrier.MovingDensity.Symbol.turn
#print axioms MigrationGeometry.Carrier.MovingDensity.Symbol.normalized
#print axioms MigrationGeometry.Carrier.MovingDensity.Split.Five.normalized
