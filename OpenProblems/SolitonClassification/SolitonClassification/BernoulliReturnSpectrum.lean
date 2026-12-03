import SolitonClassification.BernoulliReturnBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace ClosedSimilarity.BernoulliReturn
open Matrix SolitonClassification.Rotating

def pencil (A : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j=>(if i=j then x else 0)-A i j

theorem factor_return {A : Matrix (Fin 3) (Fin 3) ℝ} (vol : A.det=1) (neutral : (pencil A 1).det=0)
    (x : ℝ) : (pencil A x).det=(x-1)*(x^2-(A 0 0+A 1 1+A 2 2-1)*x+1) := by
  simp (config:={decide:=true}) [pencil,Matrix.det_fin_three] at neutral vol ⊢
  linear_combination x*neutral+(x-1)*vol

theorem transverse_pitch {A : Matrix (Fin 3) (Fin 3) ℝ} {B : Fin 3→ℝ}
    (neutral : (pencil A 1).det=0) (nonzero : (driftEntries A B).det≠0) :
    ¬∃w : Fin 3→ℝ, ∀i, B i=(A i 0-(if i=0 then 1 else 0))*w 0+
      (A i 1-(if i=1 then 1 else 0))*w 1+(A i 2-(if i=2 then 1 else 0))*w 2 := by
  rintro ⟨w,h⟩
  apply nonzero
  simp (config:={decide:=true}) [pencil,Matrix.det_fin_three] at neutral
  simp (config:={decide:=true}) [driftEntries,Matrix.det_fin_three,h]
  linear_combination -(w 2)*neutral

theorem bernoulli_hyperbolic_pair {A : Matrix (Fin 3) (Fin 3) ℝ} {B : Fin 3→ℝ}
    (ha : ∀i j,(sectionBounds i j).Contains (A i j)) (hb : ∀i,(pitchBounds i).Contains (B i))
    (vol : A.det=1) (neutral : (pencil A 1).det=0) :
    ∃S U : ℝ, 0<S ∧ S<1/15 ∧ 15<U ∧ S*U=1 ∧
      ∀x,(pencil A x).det=(x-1)*(x-S)*(x-U) := by
  let t:=A 0 0+A 1 1+A 2 2-1
  let r:=Real.sqrt (t^2-4)
  have tr:=(return_bounds ha hb).1.1
  have t16 : 16<t := by dsimp [t];linarith
  have d0 : 0≤t^2-4 := by nlinarith [sq_nonneg (t-16)]
  have eq : r^2=t^2-4 := Real.sq_sqrt d0
  have r0 : 0≤r := Real.sqrt_nonneg _
  have r14 : 14<r := by nlinarith [sq_nonneg (t-16),sq_nonneg (r-14)]
  let U:=(t+r)/2
  let S:=(t-r)/2
  have big : 15<U := by dsimp [U];linarith
  have prod : S*U=1 := by dsimp [S,U];nlinarith
  have pos : 0<S := pos_of_mul_pos_left (by linarith : 0<S*U) (by linarith)
  refine ⟨S,U,pos,?_,big,prod,?_⟩
  · nlinarith [mul_lt_mul_of_pos_left big pos]
  · intro x
    rw [factor_return vol neutral]
    change (x-1)*(x^2-t*x+1)=_
    have sum : S+U=t := by dsimp [S,U];ring
    linear_combination (x^2-x)*sum+(1-x)*prod

private theorem positive_pair {t : ℝ} (gt : 2<t) :
    ∃s u : ℝ,0<s ∧ s<1 ∧ 1<u ∧ s+u=t ∧ s*u=1 := by
  let r:=Real.sqrt (t^2-4)
  have eq : r^2=t^2-4 := Real.sq_sqrt (by nlinarith [sq_nonneg (t-2)])
  have r0 : 0≤r := Real.sqrt_nonneg _
  let u:=(t+r)/2
  let s:=(t-r)/2
  have big : 1<u := by dsimp [u];linarith
  have prod : s*u=1 := by dsimp [s,u];nlinarith
  have pos : 0<s := pos_of_mul_pos_left (by linarith : 0<s*u) (by linarith)
  exact ⟨s,u,pos,by nlinarith [mul_lt_mul_of_pos_left big pos],big,by dsimp [s,u];ring,prod⟩

theorem hyperbolic_factor {A : Matrix (Fin 3) (Fin 3) ℝ}
    (vol : A.det=1) (neutral : (pencil A 1).det=0) (gap : 2< |A 0 0+A 1 1+A 2 2-1|) :
    ∃s u : ℝ, |s|<1 ∧ 1< |u| ∧ s*u=1 ∧ ∀x,(pencil A x).det=(x-1)*(x-s)*(x-u) := by
  let t:=A 0 0+A 1 1+A 2 2-1
  have roots : ∃s u : ℝ,|s|<1 ∧ 1< |u| ∧ s+u=t ∧ s*u=1 := by
    by_cases pos : 0≤t
    · have g : 2<t := by change 2< |t| at gap;rwa [abs_of_nonneg pos] at gap
      obtain ⟨s,u,hs,ls,hu,sum,prod⟩:=positive_pair g
      exact ⟨s,u,by rwa [abs_of_pos hs],by rwa [abs_of_pos (by linarith : 0<u)],sum,prod⟩
    · have g : 2< -t := by change 2< |t| at gap;rwa [abs_of_neg (lt_of_not_ge pos)] at gap
      obtain ⟨s,u,hs,ls,hu,sum,prod⟩:=positive_pair g
      exact ⟨-s,-u,by rwa [abs_neg,abs_of_pos hs],by rwa [abs_neg,abs_of_pos (by linarith : 0<u)],
        by linarith,by simpa using prod⟩
  obtain ⟨s,u,hs,hu,sum,prod⟩:=roots
  refine ⟨s,u,hs,hu,prod,fun x=>?_⟩
  rw [factor_return vol neutral]
  change (x-1)*(x^2-t*x+1)=_
  linear_combination (x^2-x)*sum+(1-x)*prod

#print axioms hyperbolic_factor
#print axioms factor_return
#print axioms transverse_pitch
#print axioms bernoulli_hyperbolic_pair
end ClosedSimilarity.BernoulliReturn
