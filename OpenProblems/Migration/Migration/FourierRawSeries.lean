import Migration.FourierRawFields

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input

def Raw.cosineTerm (a : Raw) (u : ℤ × ℤ) (t x : ℝ) :=
  (if a.time=0 then 1 else 2*Real.cos ((a.time:ℝ)*t))*
  (if a.space=0 then 1 else 2)*realPart ((a.space:ℝ)*x) u.1 u.2

private theorem cosine_expand (a : Raw) (s : Spec) (t x : ℝ) (coeff : ℤ→ℤ→ℤ×ℤ) :
    ((a.expand s).map (fun z=>realPart (z.phase t x) (coeff z.re z.im).1 (coeff z.re z.im).2)).sum=
      a.cosineTerm (coeff (a.numerator s).1 (a.numerator s).2) t x := by
  by_cases ht : a.time=0 <;> by_cases hx : a.space=0 <;>
    simp [Raw.expand,Raw.cosineTerm,Raw.mode,Mode.phase,realPart,ht,hx,Real.cos_add,Real.sin_add] <;> ring

private theorem cosine_list (l : List Raw) (s : Spec) (t x : ℝ) (coeff : ℤ→ℤ→ℤ×ℤ) :
    ((l.flatMap (Raw.expand · s)).map (fun z=>realPart (z.phase t x) (coeff z.re z.im).1 (coeff z.re z.im).2)).sum=
      (l.map fun a=>a.cosineTerm (coeff (a.numerator s).1 (a.numerator s).2) t x).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,List.map_append,List.sum_append,cosine_expand,ih,List.map_cons,List.sum_cons]

/-- Exact normalization of the field generated from the quadrant array and
the same normalization of its conjugate-symmetric rounded version. -/
theorem rawField_values (l : List Raw) (s : Spec) (t x : ℝ)
    (hd : 0<s.divisor) (hF : 0<s.grid) :
    (rawField s l t x).actual=(l.map (fun a=>a.cosineTerm (a.numerator s) t x)).sum/((s.divisor:ℝ)*s.grid) ∧
    (rawField s l t x).center=(l.map (fun a=>a.cosineTerm
      (nearest s.divisor (a.numerator s).1, nearest s.divisor (a.numerator s).2) t x)).sum/(s.grid:ℝ) := by
  have h:=field_values hd hF (l.flatMap (Raw.expand · s)) t x
  have ex:=cosine_list l s t x (fun a b=>(a,b))
  have ce:=cosine_list l s t x (fun a b=>(nearest s.divisor a,nearest s.divisor b))
  dsimp only at ex ce
  simpa only [rawField,ex,ce] using h

end MigrationGeometry.NormalJacobi.Rounding.Input
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.rawField_values
