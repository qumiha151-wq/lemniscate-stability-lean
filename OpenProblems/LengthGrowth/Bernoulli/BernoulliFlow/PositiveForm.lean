import SolitonClassification.Turning.Circle

/-! # An integer check for a nonnegative quadratic form -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

namespace Gram

abbrev Row := List ℤ
abbrev Table := List Row

def dot : Row → List ℝ → ℝ
  | a::r,x::v => (a:ℝ)*x+dot r v
  | _,_ => 0

/-- An upper triangular table represents a symmetric matrix. -/
def form : Table → List ℝ → ℝ
  | (a::r)::m,x::v => (a:ℝ)*x^2+2*x*dot r v+form m v
  | _,_ => 0

def entry (d a b r s : ℤ) := (a*s-b*r)/d
def update (d a b : ℤ) (r s : Row) : Row := List.zipWith (entry d a b) r s

def checked (d a b : ℤ) : Row → Row → Bool
  | [],[] => true
  | i::r,j::s => decide (d*entry d a b i j=a*j-b*i) && checked d a b r s
  | _,_ => false

theorem dot_update (d a b : ℤ) (r s : Row)
    (good : checked d a b r s=true) (v : List ℝ) :
    (d:ℝ)*dot (update d a b r s) v=(a:ℝ)*dot s v-(b:ℝ)*dot r v := by
  induction r generalizing s v with
  | nil =>
    cases s with
    | nil => simp [dot,update]
    | cons => simp [checked] at good
  | cons i r ih =>
    cases s with
    | nil => simp [checked] at good
    | cons j s =>
      rw [checked,Bool.and_eq_true] at good
      have h : (d:ℝ)*entry d a b i j=(a:ℝ)*j-(b:ℝ)*i := by
        exact_mod_cast of_decide_eq_true good.1
      cases v with
      | nil => simp [dot]
      | cons x v =>
        rw [show update d a b (i::r) (j::s)=entry d a b i j::update d a b r s by rfl,
          dot,dot,dot]
        linear_combination x*h + ih s good.2 v

def reduce (d a : ℤ) : Row → Table → Table
  | b::r,s::m => update d a b (b::r) s::reduce d a r m
  | _,_ => []

def goodStep (d a : ℤ) : Row → Table → Bool
  | [],[] => true
  | b::r,s::m => checked d a b (b::r) s && goodStep d a r m
  | _,_ => false

theorem schur (d a : ℤ) (r : Row) (m : Table)
    (good : goodStep d a r m=true) (v : List ℝ) :
    (d:ℝ)*form (reduce d a r m) v=(a:ℝ)*form m v-(dot r v)^2 := by
  induction r generalizing m v with
  | nil =>
    cases m with
    | nil => simp [reduce,form,dot]
    | cons => simp [goodStep] at good
  | cons b r ih =>
    cases m with
    | nil => simp [goodStep] at good
    | cons s m =>
      cases s with
      | nil => simp [goodStep,checked] at good
      | cons c s =>
        rw [goodStep,Bool.and_eq_true,checked,Bool.and_eq_true] at good
        have h : (d:ℝ)*entry d a b b c=(a:ℝ)*c-(b:ℝ)*b := by
          exact_mod_cast of_decide_eq_true good.1.1
        cases v with
        | nil => simp [form,dot]
        | cons x v =>
          rw [reduce,show update d a b (b::r) (c::s)=entry d a b b c::update d a b r s by rfl,
            form,form,dot]
          linear_combination x^2*h+2*x*dot_update d a b r s good.1.2 v + ih m good.2 v

def test : ℕ → ℤ → Table → Bool
  | 0,_,[] => true
  | n+1,d,(a::r)::m =>
    decide (0<a) && goodStep d a r m && test n a (reduce d a r m)
  | _,_,_ => false

theorem sound {n : ℕ} {d : ℤ} {m : Table} (t : test n d m=true) (hd : 0<d) (v : List ℝ) :
    0≤form m v := by
  induction n generalizing d m v with
  | zero =>
    cases m with
    | nil => simp [form]
    | cons => simp [test] at t
  | succ n ih =>
    cases m with
    | nil => simp [test] at t
    | cons r m =>
      cases r with
      | nil => simp [test] at t
      | cons a r =>
        rw [test,Bool.and_eq_true,Bool.and_eq_true] at t
        have ha := of_decide_eq_true t.1.1
        have h : (0:ℝ)<a := by exact_mod_cast ha
        cases v with
        | nil => simp [form]
        | cons x v =>
          have j := mul_nonneg (show (0:ℝ)≤d by exact_mod_cast hd.le)
            (ih t.2 ha v)
          rw [schur d a r m t.1.2] at j
          rw [form]
          apply (mul_nonneg_iff_of_pos_left h).mp
          linarith only [j,sq_nonneg ((a:ℝ)*x+dot r v)]

end Gram

end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.Gram.dot_update
#print axioms BernoulliFlow.Contraction.Gram.schur
#print axioms BernoulliFlow.Contraction.Gram.sound
