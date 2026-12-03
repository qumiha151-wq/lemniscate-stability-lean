import Migration.FourierRawSeries
import Migration.RiccatiFourierForm

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input
open FourierWitness

def Mode.monomial (z : Mode) : Poly :=
  AddMonoidAlgebra.single (z.time,z.space) (⟨(z.re:ℝ),(z.im:ℝ)⟩ : ℂ)

def modesPoly (l : List Mode) : Poly := l.foldr (fun z p => z.monomial+p) 0

theorem modesPoly_eq_sum (l : List Mode) : modesPoly l=(l.map Mode.monomial).sum := by
  induction l with
  | nil => rfl
  | cons z l ih => simpa only [modesPoly,List.foldr_cons,List.map_cons,List.sum_cons] using congrArg (z.monomial+·) ih

def Mode.reflected (z : Mode) : Mode := ⟨-z.time,-z.space,z.re,-z.im⟩

/-- Time is expanded from the cosine pair before taking the conjugate
spatial reflection. The integer imaginary coordinate is negated after rounding. -/
def Raw.signedModes (a : Raw) (u : ℤ×ℤ) : List Mode :=
  let point := fun j : ℤ => (⟨j,a.space,u.1,u.2⟩ : Mode)
  let pos := if a.time=0 then [point 0] else [point a.time,point (-(a.time:ℤ))]
  if a.space=0 then pos else pos++pos.map Mode.reflected

def Raw.roundedPair (a : Raw) (s : Spec) : ℤ × ℤ :=
  (nearest s.divisor (a.numerator s).1,nearest s.divisor (a.numerator s).2)

def signedModes (s : Spec) (l : List Raw) : List Mode :=
  l.flatMap fun a => a.signedModes (a.roundedPair s)

def centerPoly (s : Spec) (l : List Raw) : Poly := modesPoly (signedModes s l)

theorem Mode.eval_monomial (z : Mode) (t x : ℝ) :
    eval t x z.monomial=(⟨(z.re:ℝ),(z.im:ℝ)⟩:ℂ)*Complex.exp ((z.phase t x:ℂ)*Complex.I) := by
  unfold Mode.monomial eval
  rw [AddMonoidAlgebra.lift_single]
  rfl

theorem Mode.eval_monomial_re (z : Mode) (t x : ℝ) :
    (eval t x z.monomial).re=realPart (z.phase t x) z.re z.im := by
  rw [Mode.eval_monomial,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp [Complex.mul_re,realPart,Complex.cos_ofReal_re,Complex.sin_ofReal_re]

theorem Mode.eval_monomial_im (z : Mode) (t x : ℝ) :
    (eval t x z.monomial).im=(z.re:ℝ)*Real.sin (z.phase t x)+(z.im:ℝ)*Real.cos (z.phase t x) := by
  rw [Mode.eval_monomial,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp [Complex.mul_im,Complex.cos_ofReal_re,Complex.sin_ofReal_re]

private theorem Raw.signedModes_eval (a : Raw) (u : ℤ×ℤ) (t x : ℝ)
    (h0 : a.space=0 → u.2=0) :
    eval t x (modesPoly (a.signedModes u))=(a.cosineTerm u t x:ℂ) := by
  by_cases ht : a.time=0 <;> by_cases hx : a.space=0
  all_goals
    apply Complex.ext <;> simp only [Complex.ofReal_re,Complex.ofReal_im] <;>
      simp [Raw.signedModes,modesPoly_eq_sum,Raw.cosineTerm,Mode.eval_monomial_re,
        Mode.eval_monomial_im,Mode.reflected,Mode.phase,realPart,ht,hx,h0,Real.cos_add,Real.sin_add] <;> ring

theorem Raw.roundedPair_zeroSpace (s : Spec) (a : Raw) (hd : 0<s.divisor)
    (hk : a.space=0) (hi : a.im=0) : (a.roundedPair s).2=0 := by
  have hn : (a.numerator s).2=0 := by
    by_cases h : s.order=0
    · simp [Raw.numerator,h,hi]
    · simp [Raw.numerator,hk,zero_pow h]
  simp only [Raw.roundedPair,hn,nearest,mul_zero,zero_add]
  exact Int.ediv_eq_zero_of_lt (by positivity) (by omega)

theorem centerPoly_eval (s : Spec) (l : List Raw) (t x : ℝ) (hd : 0<s.divisor) (hf : 0<s.grid)
    (h0 : ∀a∈l, a.space=0 → a.im=0) :
    eval t x (centerPoly s l)=(((s.grid:ℝ)*(rawField s l t x).center:ℝ):ℂ) := by
  rw [mul_comm (s.grid:ℝ), (rawField_values l s t x hd hf).2,div_mul_cancel₀ _ (by exact_mod_cast hf.ne')]
  change eval t x (modesPoly (signedModes s l))=
    (((l.map fun a => a.cosineTerm (a.roundedPair s) t x).sum:ℝ):ℂ)
  induction l with
  | nil => simp [signedModes,modesPoly_eq_sum]
  | cons a l ih =>
    have ha:=a.signedModes_eval (a.roundedPair s) t x
      (fun hk=>a.roundedPair_zeroSpace s hd hk (h0 a (by simp) hk))
    have hl:=ih (fun b hb=>h0 b (List.mem_cons_of_mem _ hb))
    simpa [signedModes,modesPoly_eq_sum,List.map_append,List.sum_append] using congrArg₂ (·+·) ha hl

def zeroSpaceCheck (l : List Raw) : Bool := l.all fun a=>decide (a.space≠0 ∨ a.im=0)

theorem centerPoly_eval_of_check (s : Spec) (l : List Raw) (t x : ℝ) (hd : 0<s.divisor)
    (hf : 0<s.grid) (h : zeroSpaceCheck l=true) :
    eval t x (centerPoly s l)=(((s.grid:ℝ)*(rawField s l t x).center:ℝ):ℂ) := by
  apply centerPoly_eval s l t x hd hf
  intro a ha hk
  have q : a.space≠0 ∨ a.im=0 := of_decide_eq_true (List.all_eq_true.mp h a ha)
  exact q.resolve_left fun hn=>hn hk

end MigrationGeometry.NormalJacobi.Rounding.Input
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.centerPoly_eval
