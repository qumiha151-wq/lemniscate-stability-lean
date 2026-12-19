import BernoulliFlow.PositiveForm

/-! # Collecting the coefficients of a polynomial quadratic form -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

namespace Gram

structure Index where
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  r : ℕ
  deriving DecidableEq

def rank (x : Index) := x.i+16*(x.j+4*(x.k+4*(x.l+8*x.r)))

abbrev Terms := List (Index × ℤ)

structure Point where
  u : ℝ
  w : ℝ
  v : ℝ
  coord : ℕ → ℝ

def val (p : Point) (x : Index) :=
  p.u^x.i*p.w^x.j*p.v^x.k*p.coord x.l*p.coord x.r

def eval (p : Point) : Terms → ℝ
  | [] => 0
  | (x,a)::t => (a:ℝ)*val p x+eval p t

theorem eval_append (p : Point) (l r : Terms) : eval p (l++r)=eval p l+eval p r := by
  induction l with
  | nil => simp [eval]
  | cons a l ih =>
    obtain ⟨k,a⟩:=a
    rw [List.cons_append,eval,eval,ih,add_assoc]

/-- Combine matching terms. The cutoff only affects efficiency. -/
def glue : ℕ → Terms → Terms → Terms
  | 0,x,y => x++y
  | _+1,[],y => y
  | _+1,x,[] => x
  | n+1,(i,a)::x,(j,b)::y =>
    if i=j then (i,a+b)::glue n x y
    else if rank i < rank j then (i,a)::glue n x ((j,b)::y)
    else (j,b)::glue n ((i,a)::x) y

theorem eval_glue (p : Point) (n : ℕ) (x y : Terms) :
    eval p (glue n x y)=eval p x+eval p y := by
  induction n generalizing x y with
  | zero => rw [glue,eval_append]
  | succ n ih =>
    cases x with
    | nil => simp [glue,eval]
    | cons i x =>
      cases y with
      | nil => simp [glue,eval]
      | cons j y =>
        obtain ⟨i,a⟩:=i
        obtain ⟨j,b⟩:=j
        rw [glue]
        split
        · subst j;rw [eval,eval,eval,ih,Int.cast_add];ring
        · split <;> rw [eval,ih] <;> simp only [eval] <;> ring

end Gram

end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.Gram.eval_glue
