import Migration.RiccatiRoundingTransfer

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input

/-- A signed time/space Fourier mode. Before normalization its exact
coefficient is (re+i*im)/d in units of one rounding-grid step. -/
structure Mode where
  time : ℤ
  space : ℤ
  re : ℤ
  im : ℤ
  deriving Repr

def nearest (d : ℕ) (n : ℤ) : ℤ := (2*n+d)/(2*d)
def realPart (θ : ℝ) (a b : ℤ) : ℝ := (a:ℝ)*Real.cos θ-(b:ℝ)*Real.sin θ
def size (a b : ℤ) := a.natAbs+b.natAbs

private theorem real_bound (θ : ℝ) (a b : ℤ) : |realPart θ a b|≤size a b := by
  calc _ ≤ |(a:ℝ)*Real.cos θ|+|(b:ℝ)*Real.sin θ| := abs_sub _ _
       _ ≤ |(a:ℝ)| * 1+|(b:ℝ)| * 1 := by
         simp only [abs_mul]
         exact add_le_add (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
           (abs_nonneg _)) (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)
           (abs_nonneg _))
       _ = _ := by simp [size]

def Mode.phase (z : Mode) (t x : ℝ) := (z.time:ℝ)*t+(z.space:ℝ)*x
def Mode.centerSize (d : ℕ) (z : Mode) := size (nearest d z.re) (nearest d z.im)
def Mode.errorSize (d : ℕ) (z : Mode) := size (z.re-nearest d z.re*d) (z.im-nearest d z.im*d)

def Mode.asValue (d : ℕ) (z : Mode) (t x : ℝ) : Value where
  actual := realPart (z.phase t x) z.re z.im
  center := d*realPart (z.phase t x) (nearest d z.re) (nearest d z.im)
  cap := d*(z.centerSize d:ℝ)
  radius := z.errorSize d
  cap_bound := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ)≤d)]
    exact mul_le_mul_of_nonneg_left (real_bound ..) (Nat.cast_nonneg _)
  error_bound := by
    have eqn : realPart (z.phase t x) z.re z.im-
        d*realPart (z.phase t x) (nearest d z.re) (nearest d z.im) =
        realPart (z.phase t x) (z.re-nearest d z.re*d) (z.im-nearest d z.im*d) := by
      unfold realPart; push_cast; ring
    rw [eqn]; exact real_bound ..

def accumulate (d : ℕ) (t x : ℝ) : List Mode → Value
  | [] => ⟨0,0,0,0,by simp,by simp⟩
  | z::rest => (z.asValue d t x).plus (accumulate d t x rest)

theorem accumulate_bounds (d : ℕ) (t x : ℝ) (l : List Mode) :
    (accumulate d t x l).cap=d*((l.map (Mode.centerSize d)).sum:ℕ) ∧
    (accumulate d t x l).radius=((l.map (Mode.errorSize d)).sum:ℕ) := by
  induction l with
  | nil => simp [accumulate]
  | cons z rest ih =>
    simp only [accumulate,Value.plus,Mode.asValue,List.map_cons,List.sum_cons,Nat.cast_add]
    rw [ih.1,ih.2,mul_add]
    exact ⟨rfl,rfl⟩

def field (d f : ℕ) (t x : ℝ) (l : List Mode) : Value :=
  (accumulate d t x l).scaled (1/((d:ℝ)*f)) (by positivity)

theorem field_bounds {d f : ℕ} (hd : 0<d) (hf : 0<f) (l : List Mode) (t x : ℝ) :
    (field d f t x l).cap=((l.map (Mode.centerSize d)).sum:ℕ)/(f:ℝ) ∧
    (field d f t x l).radius=((l.map (Mode.errorSize d)).sum:ℕ)/((d:ℝ)*f) := by
  have q:=accumulate_bounds d t x l
  have dn : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  have fnn : (f:ℝ)≠0 := by exact_mod_cast hf.ne'
  simp only [field,Value.scaled,q.1,q.2]
  constructor <;> field_simp

/-- The represented functions themselves are the full finite trigonometric
sum and its coefficientwise grid rounding at every pair of phases. -/
theorem field_values {d f : ℕ} (hd : 0<d) (hf : 0<f) (l : List Mode) (t x : ℝ) :
    (field d f t x l).actual=(l.map (fun z=>realPart (z.phase t x) z.re z.im)).sum/((d:ℝ)*f) ∧
    (field d f t x l).center=(l.map (fun z=>realPart (z.phase t x) (nearest d z.re) (nearest d z.im))).sum/(f:ℝ) := by
  have a : (accumulate d t x l).actual=(l.map (fun z=>realPart (z.phase t x) z.re z.im)).sum ∧
      (accumulate d t x l).center=d*(l.map (fun z=>realPart (z.phase t x) (nearest d z.re) (nearest d z.im))).sum := by
    induction l with
    | nil => simp [accumulate]
    | cons z rest ih => simp only [accumulate,Value.plus,Mode.asValue,List.map_cons,List.sum_cons,ih.1,ih.2,mul_add,and_self]
  have dn : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  have fnn : (f:ℝ)≠0 := by exact_mod_cast hf.ne'
  simp only [field,Value.scaled,a.1,a.2]
  constructor <;> field_simp

end MigrationGeometry.NormalJacobi.Rounding.Input
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.field_values
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.field_bounds
