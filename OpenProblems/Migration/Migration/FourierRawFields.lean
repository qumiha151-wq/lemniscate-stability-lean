import Migration.FourierRawData
import Migration.FourierInputRounding

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input

def Raw.mode (a : Raw) (s : Spec) (j : ℤ) : Mode :=
  ⟨j,a.space,(a.numerator s).1,(a.numerator s).2⟩

/-- The real part of a conjugate-reflected space mode contributes a
second identical summand, with rounding performed on the positive mode. -/
def Raw.expand (a : Raw) (s : Spec) : List Mode :=
  let t := if a.time=0 then [a.mode s 0] else [a.mode s a.time,a.mode s (-a.time)]
  if a.space=0 then t else t++t

theorem reflected_real (t x : ℝ) (j k r v : ℤ) :
    realPart (((-j:ℤ):ℝ)*t+((-k:ℤ):ℝ)*x) r (-v) =
    realPart ((j:ℝ)*t+(k:ℝ)*x) r v := by
  push_cast
  rw [show -(j:ℝ)*t+ -(k:ℝ)*x= -((j:ℝ)*t+(k:ℝ)*x) by ring]
  simp only [realPart,Real.cos_neg,Real.sin_neg,Int.cast_neg]
  ring

def counts (s : Spec) (l : List Raw) : ℕ × ℕ :=
  l.foldr (fun a b =>
    let z:=a.mode s 0
    (a.copies*z.centerSize s.divisor+b.1,a.copies*z.errorSize s.divisor+b.2)) (0,0)

private theorem mode_counts (a : Raw) (s : Spec) :
    ((a.expand s).map (Mode.centerSize s.divisor)).sum=a.copies*(a.mode s 0).centerSize s.divisor ∧
    ((a.expand s).map (Mode.errorSize s.divisor)).sum=a.copies*(a.mode s 0).errorSize s.divisor := by
  by_cases ht : a.time=0 <;> by_cases hx : a.space=0 <;>
    simp [Raw.expand,Raw.copies,Raw.mode,Mode.centerSize,Mode.errorSize,ht,hx] <;> omega

theorem source_counts (s : Spec) (l : List Raw) :
    (((l.flatMap (Raw.expand · s)).map (Mode.centerSize s.divisor)).sum,
     ((l.flatMap (Raw.expand · s)).map (Mode.errorSize s.divisor)).sum)=counts s l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ic:=congrArg Prod.fst ih
    have ie:=congrArg Prod.snd ih
    dsimp only at ic ie
    simp only [List.flatMap_cons,List.map_append,List.sum_append,(mode_counts a s).1,
      (mode_counts a s).2,ic,ie,counts,List.foldr_cons]

def rawField (s : Spec) (l : List Raw) (t x : ℝ) :=
  field s.divisor s.grid t x (l.flatMap (Raw.expand · s))

def fits (s : Spec) (l : List Raw) (L : ℕ) (b : Bound) : Bool :=
  let n:=counts s l
  decide (0<s.divisor ∧ 0<s.grid ∧ 0<L ∧ n.1*L=b.center*s.grid ∧
    n.2*L=b.error*(s.divisor*s.grid))

theorem agrees_of_fits (s : Spec) (l : List Raw) (L : ℕ) (b : Bound)
    (h : fits s l L b=true) (t x : ℝ) : agrees L b (rawField s l t x) := by
  obtain ⟨hd,hf,hL,hc,he⟩ := of_decide_eq_true (show decide _=true from h)
  have qb:=field_bounds hd hf (l.flatMap (Raw.expand · s)) t x
  have q:=source_counts s l
  have a:=congrArg Prod.fst q
  have e:=congrArg Prod.snd q
  dsimp only at a e
  rw [a,e] at qb
  have d' : 0<(s.divisor:ℝ) := by exact_mod_cast hd
  have f' : 0<(s.grid:ℝ) := by exact_mod_cast hf
  have l' : 0<(L:ℝ) := by exact_mod_cast hL
  unfold agrees rawField
  rw [qb.1,qb.2]
  constructor
  · apply (div_eq_div_iff f'.ne' l'.ne').mpr
    exact_mod_cast hc
  · apply (div_eq_div_iff (mul_pos d' f').ne' l'.ne').mpr
    exact_mod_cast he

end MigrationGeometry.NormalJacobi.Rounding.Input
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.agrees_of_fits
