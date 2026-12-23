import Migration.Carrier.MovingDensity.LogEquation

/-! # The two varying coefficients map the full solution weights back to the original input weights -/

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

def R (d x : ℝ) := |sin x|+d
def W (d μ : ℝ) : Row → ℝ → ℝ
  | .G => fun x => μ+1/R d x
  | .J => fun x => 1+μ*R d x
  | .P => R d

theorem Rpos (p : 0<d) (x : ℝ) : 0<R d x := add_pos_of_nonneg_of_pos (abs_nonneg _) p

theorem Rge (d x : ℝ) : d≤R d x := le_add_of_nonneg_left (abs_nonneg _)

theorem Wpos (p : 0<d) (m : 0<μ) (i : Row) (x : ℝ) : 0<W d μ i x := by
  have r := Rpos p x
  cases i <;> simp only [W] <;> positivity

structure Input (d μ : ℝ) (f : Data) (N : ℝ) : Prop where
  pos : 0≤N
  row : ∀ i x, ‖f.val i x‖≤N*W d μ i x

namespace Input

theorem mono (a : Input d μ f N) (p : 0<d) (m : 0<μ) (h : N≤K) : Input d μ f K :=
  ⟨a.pos.trans h,fun i x => (a.row i x).trans
    (mul_le_mul_of_nonneg_right h (Wpos p m i x).le)⟩

theorem sub (a : Input d μ f K) (b : Input d μ g L) : Input d μ (f-g) (K+L) := by
  refine ⟨add_nonneg a.pos b.pos,fun i x => ?_⟩
  rw [add_mul]
  exact (norm_sub_le (f.val i x) (g.val i x)).trans (add_le_add (a.row i x) (b.row i x))

theorem smul (a : Input d μ f K) (h : 0≤L) : Input d μ (L • f) (L*K) := by
  refine ⟨mul_nonneg h a.pos,fun i x => ?_⟩
  change ‖L • f.val i x‖≤_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h,mul_assoc]
  exact mul_le_mul_of_nonneg_left (a.row i x) h

theorem nat (a : Input d μ f K) (n : ℕ) : Input d μ (n • f) (n*K) := by
  simpa only [Nat.cast_smul_eq_nsmul] using a.smul (Nat.cast_nonneg (α:=ℝ) n)

theorem sum {ι : Type} {D : ι → Data} {A : ι → ℝ} (r : Finset ι)
    (h : ∀ j ∈ r, Input d μ (D j) (A j)) :
    Input d μ (∑ j ∈ r, D j) (∑ j ∈ r, A j) := by
  refine ⟨Finset.sum_nonneg fun j hj => (h j hj).pos,fun i x => ?_⟩
  let v := (coordinate i x).comp dataSpace.subtypeL
  change ‖v _‖≤_
  rw [map_sum,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => (h j hj).row i x)

theorem size (a : Input d μ f N) (b : Params d w) (m : 0<μ) (l : μ^2=1+|w.im|) :
    (b.chart f).Size μ N := ⟨m,l,a.pos,a.row .G,a.row .J,a.row .P⟩

end Input

end

/-! ## The original sharp solution norm measured on the fixed space -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {g : Data} {n : ℕ}

def value (d μ : ℝ) (s : State) (x : ℝ) : ℝ :=
  μ*‖s.val .y x‖+‖s.val .z x‖+‖s.val .zq x‖/W d μ .G x+
    R d x*‖s.val .b x‖+‖s.val .current x‖/W d μ .J x+
    (1/μ+d)*‖s.val .b 0‖+R d x^2*‖s.val .r x‖/W d μ .J x

def Output (d μ : ℝ) (s : State) (K : ℝ) : Prop := ∀ x, value d μ s x≤K

def loss (d : ℝ) := (213820*Phase.heightC)*Peaks.cost d

theorem Params.loss_ge (h : Params d w) : 1≤loss d := by
  have i := Peaks.cost_ge h.pos h.small
  unfold loss
  nlinarith [Phase.height_large]

theorem Params.estimate (a : Params d w) (m : 0<μ) (l : μ^2=1+|w.im|)
    (h : Input d μ (system d w s) K) : Output d μ s (loss d*K) := by
  intro x
  have e := (a.solves (s:=s) rfl).estimate a.thin (h.size a m l) x
  unfold value
  rw [←(dz s x).deriv]
  exact e

structure Caps (d μ : ℝ) (s : State) (K x : ℝ) : Prop where
  pos : 0≤K
  y : μ*‖s.val .y x‖≤K
  z : ‖s.val .z x‖≤K
  zq : ‖s.val .zq x‖≤K*W d μ .G x
  b : R d x*‖s.val .b x‖≤K
  current : ‖s.val .current x‖≤K*W d μ .J x
  turn : (1/μ+d)*‖s.val .b 0‖≤K
  r : R d x^2*‖s.val .r x‖≤K*W d μ .J x

theorem Output.caps (a : Output d μ s K) (p : 0<d) (m : 0<μ) (x : ℝ) :
    Caps d μ s K x := by
  have c := a x
  unfold value at c
  have u := Wpos p m .G x
  have v := Wpos p m .J x
  have z := Rpos p x
  have n₁ : 0≤μ*‖s.val .y x‖ := by positivity
  have n₂ := norm_nonneg (s.val .z x)
  have n₃ : 0≤‖s.val .zq x‖/W d μ .G x := by positivity
  have n₄ : 0≤R d x*‖s.val .b x‖ := by positivity
  have n₅ : 0≤‖s.val .current x‖/W d μ .J x := by positivity
  have n₆ : 0≤(1/μ+d)*‖s.val .b 0‖ := by positivity
  have n₇ : 0≤R d x^2*‖s.val .r x‖/W d μ .J x := by positivity
  refine ⟨?_,?_,?_,(div_le_iff₀ u).mp ?_,?_,(div_le_iff₀ v).mp ?_,?_,
    (div_le_iff₀ v).mp ?_⟩ <;> linarith only [c,n₁,n₂,n₃,n₄,n₅,n₆,n₇]

theorem Output.mono (a : Output d μ s K) (h : K≤L) : Output d μ s L :=
  fun x => (a x).trans h

theorem Caps.dr (a : Caps d μ s K x) (p : 0<d) : d*‖s.val .r x‖≤K*W d μ .G x := by
  apply le_of_mul_le_mul_left _ (Rpos p x)
  calc
    _ ≤ R d x^2*‖s.val .r x‖ := by
      rw [←mul_assoc,sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Rge d x)
        (Rpos p x).le) (norm_nonneg _)
    _ ≤ K*W d μ .J x := a.r
    _ = _ := by
      simp only [W]
      have := (Rpos p x).ne'
      field_simp
      ring

theorem Caps.d2b (a : Caps d μ s K x) (p : 0<d) : d^2*‖s.val .b x‖≤K*R d x := by
  calc
    _ ≤ R d x^2*‖s.val .b x‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le (Rge d x) _) (norm_nonneg _)
    _ = R d x*‖s.val .b x‖*R d x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right a.b (Rpos p x).le

end

/-! ## The two variations have uniform bounds without inverse powers of the thickness -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w : ℂ} {s : State} {f : Data}
variable {c : Chart}
variable {g : Data} {n : ℕ}

theorem linear_row (d : ℝ) (s : State) (x : ℝ) (i : Row) :
    (linear d s).val i x = match i with
      | .G => -(2*d*s.val .r x)
      | .J => 0
      | .P => -(2*d*(co x*s.val .z x)) := by
  change (d:ℂ) * (rows 1 0 0 0 s i x - rows 0 0 0 0 s i x) = _
  cases i <;> simp only [rowG,rowJ,rowP] <;> ring

theorem quadratic_row (d : ℝ) (s : State) (x : ℝ) (i : Row) :
    (quadratic d s).val i x = match i with
      | .G => 0
      | .J => (d:ℂ)^2 * (co x)^2 * (s.val .bq x + 2*(co x*s.val .r x))
      | .P => -((d:ℂ)^2 * (co x)^2 * s.val .b x) := by
  change (d:ℂ)^2 * (rows 0 1 0 0 s i x - rows 0 0 0 0 s i x) = _
  cases i <;> simp only [rowG,rowJ,rowP] <;> ring

theorem linear_bound (p : 0<d) (m : 0<μ) (a : Output d μ s K) :
    Input d μ (linear d s) (2*K) := by
  have r := (a.caps p m 0).pos
  refine ⟨by positivity,fun i x => ?_⟩
  have b := a.caps p m x
  rw [linear_row]
  cases i
  · simp only [norm_neg,norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
    linarith [b.dr p]
  · rw [norm_zero]
    exact mul_nonneg (by positivity) (Wpos p m .J x).le
  · simp only [norm_neg,norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,W]
    have c := (mul_le_of_le_one_left (norm_nonneg (s.val .z x)) (cos_norm x)).trans b.z
    linarith [mul_le_mul (Rge d x) c (by positivity) (Rpos p x).le]

theorem mass_fraction (p : 0<d) (h : d≤1/2) (x : ℝ) :
    ‖(d:ℂ)^2*co x^2‖ ≤ ‖wm d x‖ := by
  rw [←cast_mass,norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos p]
  apply le_trans (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (cos_norm x)))
  apply le_trans _ (le_abs_self _)
  unfold mass
  exact le_add_of_nonneg_left (mul_nonneg (by nlinarith) (sq_nonneg _))

theorem quadratic_bound (a : Params d w) (m : 0<μ) (h : Output d μ s K)
    (j : Input d μ (system d w s) L) : Input d μ (quadratic d s) (K+L) := by
  have p := a.pos
  have r := (h.caps p m 0).pos
  refine ⟨add_nonneg r j.pos,fun i x => ?_⟩
  have b := h.caps p m x
  rw [quadratic_row]
  cases i
  · rw [norm_zero]
    exact mul_nonneg (add_nonneg r j.pos) (Wpos p m .G x).le
  · let v := s.val .bq x + 2*(co x*s.val .r x)
    have e : wm d x*v = s.val .current x+(system d w s).val .J x := by
      change wm d x*v = s.val .current x+rows d ((d:ℂ)^2) w w⁻¹ s .J x
      rw [rowJ,angular_weight,←wm]
      unfold v
      abel
    change ‖_ * v‖≤_
    rw [norm_mul,add_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (mass_fraction p a.small x) (norm_nonneg _))
    rw [←norm_mul,e]
    exact (norm_add_le _ _).trans (add_le_add b.current (j.row .J x))
  · simp only [norm_neg,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,W]
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (cos_norm x))) (norm_nonneg _))
    exact (b.d2b p).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right j.pos) (Rpos p x).le)

end

end MovingDensity

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingDensity.Input.sum
#print axioms MigrationGeometry.Carrier.MovingDensity.Input.size
#print axioms MigrationGeometry.Carrier.MovingDensity.Params.estimate
#print axioms MigrationGeometry.Carrier.MovingDensity.Output.caps
#print axioms MigrationGeometry.Carrier.MovingDensity.Caps.dr
#print axioms MigrationGeometry.Carrier.MovingDensity.Caps.d2b
#print axioms MigrationGeometry.Carrier.MovingDensity.linear_bound
#print axioms MigrationGeometry.Carrier.MovingDensity.mass_fraction
#print axioms MigrationGeometry.Carrier.MovingDensity.quadratic_bound
