import Migration.FourierRawSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input

def rotatePair (n : ℕ) (r i : ℤ) : ℤ×ℤ := match n%4 with
  | 0 => (r,i)
  | 1 => (-i,r)
  | 2 => (-r,-i)
  | _ => (i,-r)

private theorem rotate_succ (n : ℕ) (r i : ℤ) :
    rotatePair (n+1) r i=(-(rotatePair n r i).2,(rotatePair n r i).1) := by
  have h : n%4<4 := Nat.mod_lt _ (by decide)
  interval_cases v : n%4 <;> simp [rotatePair,Nat.add_mod,v]

/-- Ordinary angular derivative terms before dividing by the archive denominator. -/
def Raw.derivativeTerm (a : Raw) (m : ℕ) (t x : ℝ) : ℝ :=
  (if a.space=0 then 1 else 2)*Real.cos ((a.time:ℝ)*t)*(a.space:ℝ)^m*
    realPart ((a.space:ℝ)*x) (rotatePair m a.re a.im).1 (rotatePair m a.re a.im).2

private theorem one_mode_deriv (k x : ℝ) (r i : ℤ) :
    HasDerivAt (fun y=>realPart (k*y) r i) (k*realPart (k*x) (-i) r) x := by
  unfold realPart
  have h:=((hasDerivAt_id x).const_mul k)
  apply ((h.cos.const_mul (r:ℝ)).sub (h.sin.const_mul (i:ℝ))).congr_deriv
  simp only [id_eq]
  push_cast
  ring

theorem Raw.derivativeTerm_hasDerivAt (a : Raw) (m : ℕ) (t x : ℝ) :
    HasDerivAt (a.derivativeTerm m t) (a.derivativeTerm (m+1) t x) x := by
  let v:=rotatePair m a.re a.im
  apply ((one_mode_deriv a.space x v.1 v.2).const_mul
    ((if a.space=0 then 1 else 2)*Real.cos ((a.time:ℝ)*t)*(a.space:ℝ)^m)).congr_deriv
  dsimp [v,Raw.derivativeTerm]
  rw [rotate_succ,pow_succ]
  ring

def unrounded (l : List Raw) (den : ℕ) (t x : ℝ) : ℝ :=
  (l.map (fun a=>a.derivativeTerm 0 t x)).sum/(den:ℝ)

theorem unrounded_derivative (l : List Raw) (den m : ℕ) (t : ℝ) :
    iteratedDeriv m (unrounded l den t)=
      (fun x=>(l.map (fun a=>a.derivativeTerm m t x)).sum/(den:ℝ)) := by
  have hs (k : ℕ) (x : ℝ) : HasDerivAt (fun y=>(l.map (fun a=>a.derivativeTerm k t y)).sum)
      (l.map (fun a=>a.derivativeTerm (k+1) t x)).sum x := by
    induction l with
    | nil => simpa using hasDerivAt_const x (0:ℝ)
    | cons a l ih => exact (a.derivativeTerm_hasDerivAt k t x).add ih
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun x=>((hs m x).div_const (den:ℝ)).deriv

private theorem raw_numerator_eval (a : Raw) (s : Spec) (t x : ℝ) :
    a.cosineTerm (a.numerator s) t x =
      (2*(s.grid:ℝ)*(s.rootDen:ℝ)^s.order)*a.derivativeTerm s.order t x := by
  let v:=rotatePair s.order a.re a.im
  let M : ℕ := (a.space*s.rootDen)^s.order*(if a.time=0 then 2 else 1)*s.grid
  have eg : a.numerator s=(v.1*(M:ℤ),v.2*(M:ℤ)) := rfl
  rw [eg]
  dsimp only [Raw.cosineTerm,Raw.derivativeTerm,realPart,v,M,Prod.fst,Prod.snd]
  by_cases ht : a.time=0
  · simp only [ht,↓reduceIte,Nat.cast_mul,Nat.cast_pow,Int.cast_mul,Int.cast_natCast,
      Nat.cast_zero,zero_mul,Real.cos_zero,mul_pow,Nat.cast_ofNat]
    push_cast
    ring
  · simp only [ht,↓reduceIte,Nat.cast_mul,Nat.cast_pow,Int.cast_mul,Int.cast_natCast,mul_pow,Nat.cast_one]
    push_cast
    ring

/-- For all angular orders, raw integer normalization recovers the scaled
ordinary derivative of the original unrounded cosine polynomial. -/
theorem rawField_actual_derivative (l : List Raw) (s : Spec) (t x : ℝ)
    (hp : 0<s.rootNum) (hden : 0<s.sourceDen) (hg : 0<s.grid) :
    (rawField s l t x).actual=((s.rootDen:ℝ)/s.rootNum)^s.order*
       iteratedDeriv s.order (unrounded l s.sourceDen t) x := by
  have hd : 0<s.divisor := by unfold Spec.divisor; positivity
  rw [(rawField_values l s t x hd hg).1,unrounded_derivative]
  simp_rw [raw_numerator_eval]
  have sum (as : List Raw) :
      (as.map fun a=> (2*(s.grid:ℝ)*(s.rootDen:ℝ)^s.order)*a.derivativeTerm s.order t x).sum =
       (2*(s.grid:ℝ)*(s.rootDen:ℝ)^s.order)*(as.map fun a=>a.derivativeTerm s.order t x).sum := by
    induction as with
    | nil => simp
    | cons a as ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]
  rw [sum,div_pow]
  simp only [Spec.divisor,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have h1 : (s.rootNum:ℝ)≠0 := by exact_mod_cast hp.ne'
  have h2 : (s.sourceDen:ℝ)≠0 := by exact_mod_cast hden.ne'
  have h3 : (s.grid:ℝ)≠0 := by exact_mod_cast hg.ne'
  field_simp

end MigrationGeometry.NormalJacobi.Rounding.Input
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.rawField_actual_derivative
