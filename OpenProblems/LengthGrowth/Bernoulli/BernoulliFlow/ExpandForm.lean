import BernoulliFlow.CollectTerms

/-! # Symmetric polynomial evaluations on two reflected arguments -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

namespace Gram

structure Basis where
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  neg : Bool

def base (p : Point) (x : Basis) := p.u^x.i*p.w^x.j*p.v^x.k*p.coord x.l
def mirror (p : Point) (x : Basis) := if x.neg then -base p x else base p x

def blend (p : Point) (x y : ℝ) := ((1+p.v)*x+(1-p.v)*y)/2

def pair (a b : Basis) : Index :=
  ⟨a.i+b.i,a.j+b.j,a.k+b.k+(if a.neg=b.neg then 0 else 1),a.l,b.l⟩

theorem product (p : Point) (a b : Basis) :
    val p (pair a b) = blend p (base p a*base p b) (mirror p a*mirror p b) := by
  cases i : a.neg <;> cases j : b.neg <;>
    simp [pair,base,mirror,blend,val,i,j,pow_add] <;> ring

def line (a : Basis) (c : ℤ) : Row → List Basis → Terms
  | b::s,x::t => glue 300 [(pair a x,c*b)] (line a c s t)
  | _,_ => []

theorem line_ok (p : Point) (a : Basis) (c : ℤ) (s : Row) (t : List Basis) :
    eval p (line a c s t)=(c:ℝ)*blend p (base p a*dot s (t.map (base p)))
      (mirror p a*dot s (t.map (mirror p))) := by
  induction s generalizing t with
  | nil => simp [dot,line,eval,blend]
  | cons b s ih =>
    cases t with
    | nil => simp [line,dot,eval,blend]
    | cons x t =>
      rw [line,eval_glue,eval,eval,product,Int.cast_mul,ih,
        List.map_cons,List.map_cons,dot,dot]
      unfold blend;ring

def expand : Table → List Basis → Terms
  | (a::r)::m,x::v =>
    glue 300 [(pair x x,a)] (glue 300 (line x 2 r v) (expand m v))
  | _,_ => []

theorem expand_ok (p : Point) (m : Table) (t : List Basis) :
    eval p (expand m t) = blend p (form m (t.map (base p))) (form m (t.map (mirror p))) := by
  induction m generalizing t with
  | nil => simp [form,expand,eval,blend]
  | cons a m ih =>
    cases a with
    | nil => simp [form,expand,eval,blend]
    | cons b a =>
      cases t with
      | nil => simp [form,expand,eval,blend]
      | cons x t =>
        rw [expand,eval_glue,eval_glue,eval,eval,product,line_ok,ih,
          List.map_cons,List.map_cons,form,form]
        unfold blend;push_cast;ring

theorem positive (p : Point) (m : Table) (t : List Basis)
    (hm : ∀ v,0≤form m v) (hv : |p.v| ≤ 1) : 0≤ eval p (expand m t) := by
  rw [expand_ok,blend]
  exact div_nonneg (add_nonneg (mul_nonneg (by linarith only [(abs_le.mp hv).1]) (hm _))
    (mul_nonneg (by linarith only [(abs_le.mp hv).2]) (hm _))) (by norm_num)

end Gram

end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.Gram.product
#print axioms BernoulliFlow.Contraction.Gram.expand_ok
#print axioms BernoulliFlow.Contraction.Gram.positive
