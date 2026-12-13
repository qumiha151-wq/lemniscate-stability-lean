import Migration.LocalPolynomial

noncomputable section
open scoped ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate
open GeometricRate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

/-- A power of normalized time, a signed spatial frequency and a complex coefficient. -/
abbrev Wave := ℕ × ℤ × ℂ
abbrev Series := List Wave

def val (p : Series) (y x : ℝ) : ℂ :=
  (p.map fun z => z.2.2 * (y:ℂ)^z.1 * direction ((z.2.1:ℝ)*x)).sum

def times (p : Series) (a : ℂ) : Series :=
  p.map fun z => (z.1,z.2.1,a*z.2.2)

def plus (p q : Series) : Series := p ++ q

def prodS (p q : Series) : Series :=
  p.flatMap fun z => q.map fun u => (z.1+u.1,z.2.1+u.2.1,z.2.2*u.2.2)

def conjs (p : Series) : Series :=
  p.map fun z => (z.1,-z.2.1,star z.2.2)

def reS (p : Series) : Series := times (p ++ conjs p) (1/2)

def mass (p : Series) : ℝ := (p.map fun z => ‖z.2.2‖).sum

theorem val_nil (y x : ℝ) : val [] y x = 0 := by simp [val]

theorem val_cons (z : Wave) (p : Series) (y x : ℝ) :
    val (z :: p) y x = z.2.2 * (y:ℂ)^z.1 * direction ((z.2.1:ℝ)*x) + val p y x := by
  simp [val]

theorem val_append (p q : Series) (y x : ℝ) :
    val (p ++ q) y x = val p y x + val q y x := by
  simp [val]

theorem val_plus (p q : Series) (y x : ℝ) :
    val (plus p q) y x = val p y x + val q y x :=
  val_append p q y x

theorem val_times (p : Series) (a : ℂ) (y x : ℝ) :
    val (times p a) y x = a * val p y x := by
  unfold times
  induction p with
  | nil => simp [val_nil]
  | cons z p ih =>
    simp only [List.map_cons,val_cons,ih]
    ring

private theorem sum_frequency (k l : ℤ) (x : ℝ) :
    direction (((k+l:ℤ):ℝ)*x) = direction ((k:ℝ)*x) * direction ((l:ℝ)*x) := by
  simp only [direction,Int.cast_add,add_mul,Complex.ofReal_add,Complex.exp_add]

private theorem val_row (z : Wave) (q : Series) (y x : ℝ) :
    val (q.map fun u => (z.1+u.1,z.2.1+u.2.1,z.2.2*u.2.2)) y x =
      (z.2.2 * (y:ℂ)^z.1 * direction ((z.2.1:ℝ)*x)) * val q y x := by
  induction q with
  | nil => simp [val_nil]
  | cons u q ih =>
    simp only [List.map_cons,val_cons,ih,pow_add,sum_frequency]
    ring

theorem val_prodS (p q : Series) (y x : ℝ) :
    val (prodS p q) y x = val p y x * val q y x := by
  unfold prodS
  induction p with
  | nil => simp [val_nil]
  | cons z p ih =>
    rw [List.flatMap_cons,val_append,val_row,ih,val_cons,add_mul]

private theorem reverse_frequency (k : ℤ) (x : ℝ) :
    direction (((-k:ℤ):ℝ)*x) = conj (direction ((k:ℝ)*x)) := by
  unfold direction
  rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    Int.cast_neg,neg_mul,Complex.ofReal_neg,neg_mul,mul_neg]

theorem val_conjs (p : Series) (y x : ℝ) :
    val (conjs p) y x = star (val p y x) := by
  unfold conjs
  induction p with
  | nil => simp [val_nil]
  | cons z p ih =>
    rw [List.map_cons,val_cons,ih,val_cons]
    simp only [reverse_frequency,Complex.star_def,map_add,map_mul,map_pow,Complex.conj_ofReal]

theorem val_reS (p : Series) (y x : ℝ) :
    val (reS p) y x = ((val p y x).re:ℂ) := by
  rw [reS,val_times,val_append,val_conjs,Complex.star_def,Complex.re_eq_add_conj]
  ring

theorem val_bound (p : Series) {y : ℝ} (hy : |y| ≤ 1) (x : ℝ) :
    ‖val p y x‖ ≤ mass p := by
  induction p with
  | nil => simp [val_nil,mass]
  | cons z p ih =>
    rw [val_cons,show mass (z :: p) = ‖z.2.2‖ + mass p by simp [mass]]
    apply (norm_add_le ..).trans
    refine add_le_add ?_ ih
    rw [norm_mul,norm_mul,dir_unit,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hy)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_append
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_times
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_prodS
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_conjs
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_reS
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_bound
