import Migration.LocalWords

noncomputable section
open scoped ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate
open GeometricRate ExactInitial ExactInitial.Packed
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

/-- Store the constant term once. Nonconstant terms include the reflected
conjugate with negative frequency. -/
def encodeMode (m : Mode) : Series :=
  if m.1 = 0 then [(0,0,(m.2.1:ℂ))]
  else
    let p : Series := [(0,(m.1:ℤ),(m.2.1:ℂ)+(m.2.2:ℂ)*Complex.I)]
    p ++ conjs p

def encodeModes (rows : List Mode) : Series := rows.flatMap encodeMode

def encodeLayers (d : ℕ) (hi lo : List Mode) : Series :=
  times (encodeModes hi ++ encodeModes lo) ((2:ℂ)^d)⁻¹

def encodeTable (k : ℤ) (t : Table) : Series :=
  (t.rows k).map fun z => (0,z.1,(z.2.1:ℂ)+(z.2.2:ℂ)*Complex.I)

def encodeEnd : Series :=
  times (reS (encodeTable (-64) Fejer.sampleG)) ((2:ℂ)^50)⁻¹ ++
    times (reS (encodeTable (-224) Fejer.sampleTail)) ((2:ℂ)^176)⁻¹

def encodeCheb : ℕ → Series
  | 0 => [(0,0,1)]
  | 1 => [(1,0,1)]
  | n+2 => prodS [(1,0,2)] (encodeCheb (n+1)) ++ times (encodeCheb n) (-1)

def encodeWeight (j : ℕ) : Series :=
  encodeCheb (j+2) ++ times (if j%2 = 0 then encodeCheb 0 else encodeCheb 1) (-1)

/-- The first endpoint occurs at y = -1, the second at y = 1. -/
def encodeBlend (A B : Series) : Series :=
  prodS [(0,0,1/2),(1,0,-1/2)] A ++ prodS [(0,0,1/2),(1,0,1/2)] B

def encodeTail {n : ℕ} (row : Fin n → Series) : Series :=
  (List.ofFn fun i => prodS (encodeWeight i.val) (row i)).flatten

private theorem val_encodeMode (m : Mode) (y x : ℝ) :
    val (encodeMode m) y x = Complex.ofReal
      (if m.1 = 0 then (m.2.1:ℝ) else
        2 * ((((m.2.1:ℂ)+(m.2.2:ℂ)*Complex.I) * direction ((m.1:ℝ)*x)).re)) := by
  by_cases h : m.1 = 0
  · simp [encodeMode,h,val_cons,val_nil,direction]
  · simp only [encodeMode,if_neg h,val_append,val_conjs,val_cons,val_nil,pow_zero,
      mul_one,Int.cast_natCast,add_zero,Complex.star_def,Complex.add_conj]

theorem val_encodeModes (rows : List Mode) (y x : ℝ) :
    val (encodeModes rows) y x = (oneSide rows x:ℂ) := by
  rw [oneSide_apply]
  unfold encodeModes
  induction rows with
  | nil => simp [val_nil]
  | cons m rows ih =>
    rw [List.flatMap_cons,val_append,val_encodeMode,ih,List.map_cons,
      List.sum_cons,Complex.ofReal_add]

theorem val_encodeLayers (d : ℕ) (hi lo : List Mode) (y x : ℝ) :
    val (encodeLayers d hi lo) y x = (twoLayerTail d hi lo x:ℂ) := by
  rw [encodeLayers,val_times,val_append,val_encodeModes,val_encodeModes,twoLayerTail]
  push_cast
  ring

theorem val_encodeTable (k : ℤ) (t : Table) (y x : ℝ) :
    val (encodeTable k t) y x = t.signal k x := by
  unfold val encodeTable Table.signal Table.wave
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨j,r,i⟩ _
  simp only [Function.comp_apply,pow_zero,one_mul,direction,carrier,Complex.ofReal_mul,
    Complex.ofReal_intCast,mul_assoc]

theorem val_encodeEnd (y x : ℝ) :
    val encodeEnd y x = Complex.ofReal (Fejer.endAngle x - Real.pi) := by
  rw [encodeEnd,val_append,val_times,val_times,val_reS,val_reS,val_encodeTable,
    val_encodeTable,Fejer.endAngle]
  push_cast
  ring

theorem val_encodeCheb (j : ℕ) (y x : ℝ) :
    val (encodeCheb j) y x = (pathCheb j y:ℂ) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [encodeCheb,val_cons,val_nil,pathCheb,direction]
  | one => simp [encodeCheb,val_cons,val_nil,pathCheb,direction]
  | more n a b =>
    rw [encodeCheb,val_append,val_prodS,val_times,a,b,pathCheb]
    simp [val_cons,val_nil,direction]
    ring

theorem val_encodeWeight (j : ℕ) (y x : ℝ) :
    val (encodeWeight j) y x = (pathWeight j y:ℂ) := by
  rw [encodeWeight,val_append,val_times,val_encodeCheb,pathWeight]
  split <;> rw [val_encodeCheb,pathCheb] <;> push_cast <;> ring

theorem val_encodeBlend (A B : Series) (y x : ℝ) :
    val (encodeBlend A B) y x = ((1-(y:ℂ))/2) * val A y x + ((1+(y:ℂ))/2) * val B y x := by
  rw [encodeBlend,val_append,val_prodS,val_prodS]
  simp [val_cons,val_nil,direction]
  ring

private theorem val_flatten (L : List Series) (y x : ℝ) :
    val L.flatten y x = (L.map fun p => val p y x).sum := by
  induction L with
  | nil => simp [val_nil]
  | cons p L ih => rw [List.flatten_cons,val_append,ih,List.map_cons,List.sum_cons]

theorem val_encodeTail {n : ℕ} (row : Fin n → Series) (y x : ℝ) :
    val (encodeTail row) y x = ∑ i : Fin n, (pathWeight i.val y:ℂ) * val (row i) y x := by
  rw [encodeTail,val_flatten,List.map_ofFn,Fin.sum_ofFn]
  simp only [Function.comp_apply,val_prodS,val_encodeWeight]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_encodeModes
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_encodeLayers
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_encodeTable
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_encodeEnd
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_encodeCheb
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_encodeWeight
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_encodeBlend
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_encodeTail
