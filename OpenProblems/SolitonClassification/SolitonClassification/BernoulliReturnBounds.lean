import SolitonClassification.Rotating.RationalBall
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

noncomputable section
namespace ClosedSimilarity.BernoulliReturn
open Matrix SolitonClassification.Rotating

def dyadicBox (l h : ℚ) : RationalBall := ⟨(l+h)/2,(h-l)/2⟩

def sectionBounds : Matrix (Fin 3) (Fin 3) RationalBall :=
  ![![dyadicBox ((1874372279114614941509162001105677522500862325001526519285:ℚ)*2^(-191:ℤ)) ((1874372279114614941510641319053847584584870608661437556213:ℚ)*2^(-191:ℤ)),dyadicBox ((-2121395399386189077054418301009469048288433060609874113345:ℚ)*2^(-192:ℤ)) ((-2121395399386189077052559161219983938541977676417488565057:ℚ)*2^(-192:ℤ)),dyadicBox ((4673223486177926341701022183964085132798007505963430700285:ℚ)*2^(-193:ℤ)) ((4673223486177926341704946603357500131586252121073769506045:ℚ)*2^(-193:ℤ))],![dyadicBox ((2167430780465459434585807540853195709458421487260287541569:ℚ)*2^(-187:ℤ)) ((2167430780465459434586135201318171398099087076587805516097:ℚ)*2^(-187:ℤ)),dyadicBox ((3244807832108846267842107625191661019731087468019794575815:ℚ)*2^(-188:ℤ)) ((3244807832108846267842525697273835008799954413749930820039:ℚ)*2^(-188:ℤ)),dyadicBox ((-4006114531382672524015284735153429910927632665645813375655:ℚ)*2^(-188:ℤ)) ((-4006114531382672524014835729177347280899737795482293412519:ℚ)*2^(-188:ℤ))],![dyadicBox ((-1628778907696510066463698420238125663400000482593498587229:ℚ)*2^(-187:ℤ)) ((-1628778907696510066463581654114966788996394781132188409949:ℚ)*2^(-187:ℤ)),dyadicBox ((-5466449301738770039399499521936025148977579723447663164869:ℚ)*2^(-189:ℤ)) ((-5466449301738770039399199503401690737561831124448840875461:ℚ)*2^(-189:ℤ)),dyadicBox ((3402830155681186947893234948615909777867523493204005552993:ℚ)*2^(-188:ℤ)) ((3402830155681186947893396636730880468207789130515822478177:ℚ)*2^(-188:ℤ))]]
def pitchBounds : Fin 3 → RationalBall :=
  ![dyadicBox ((-5733839592473777142444619718169610476594494222575184462025:ℚ)*2^(-191:ℤ)) ((-5733839592473777142443937607081398977639677824651994677449:ℚ)*2^(-191:ℤ)),dyadicBox ((-2410306064974468390714242255495214568136518085904059325681:ℚ)*2^(-188:ℤ)) ((-2410306064974468390713937987828873602736878247240919407857:ℚ)*2^(-188:ℤ)),dyadicBox ((5651025073079425038785698515571711812775416697491228409881:ℚ)*2^(-190:ℤ)) ((5651025073079425038786129367574304115940753324639008276505:ℚ)*2^(-190:ℤ))]

private def subB (x y : RationalBall) := RationalBall.add x (RationalBall.neg y)
private def detB (M : Matrix (Fin 3) (Fin 3) RationalBall) :=
  RationalBall.add
    (subB (RationalBall.mul (M 0 0) (subB (RationalBall.mul (M 1 1) (M 2 2)) (RationalBall.mul (M 1 2) (M 2 1))))
      (RationalBall.mul (M 0 1) (subB (RationalBall.mul (M 1 0) (M 2 2)) (RationalBall.mul (M 1 2) (M 2 0)))))
    (RationalBall.mul (M 0 2) (subB (RationalBall.mul (M 1 0) (M 2 1)) (RationalBall.mul (M 1 1) (M 2 0))))

private theorem subB_sound {a b : RationalBall} {u v : ℝ} (h : a.Contains u) (g : b.Contains v) :
    (subB a b).Contains (u-v) := RationalBall.contains_add h (RationalBall.contains_neg g)

private theorem detB_sound {E : Matrix (Fin 3) (Fin 3) RationalBall} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀i j,(E i j).Contains (A i j)) : (detB E).Contains A.det := by
  have eq : A.det=A 0 0*(A 1 1*A 2 2-A 1 2*A 2 1)-A 0 1*(A 1 0*A 2 2-A 1 2*A 2 0)+
      A 0 2*(A 1 0*A 2 1-A 1 1*A 2 0) := by rw [Matrix.det_fin_three];ring
  rw [eq]
  unfold detB
  repeat' first | apply subB_sound | apply RationalBall.contains_add | apply RationalBall.contains_neg | apply RationalBall.contains_mul | apply h

def driftEntries (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Fin 3→ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j=>if j=2 then B i else A i j-(if i=j then 1 else 0)
def driftBox (Z : Matrix (Fin 3) (Fin 3) RationalBall) (C : Fin 3→RationalBall) :
    Matrix (Fin 3) (Fin 3) RationalBall := fun i j=>if j=2 then C i else
  subB (Z i j) (RationalBall.point (if i=j then 1 else 0))
def traceBox (Z : Matrix (Fin 3) (Fin 3) RationalBall) := RationalBall.add (RationalBall.add (Z 0 0) (Z 1 1)) (Z 2 2)
def minorBox (Z : Matrix (Fin 3) (Fin 3) RationalBall) (C : Fin 3→RationalBall) := detB (driftBox Z C)

theorem bounds_sound {b : RationalBall} {x : ℝ} (hx : b.Contains x) (l h : ℚ)
    (lo : l<b.center-b.radius) (hi : b.center+b.radius<h) : (l:ℝ)<x ∧ x<(h:ℝ) := by
  have val:=abs_le.mp hx
  have low : (l:ℝ)<(b.center:ℝ)-b.radius := by exact_mod_cast lo
  have high : (b.center:ℝ)+b.radius<(h:ℝ) := by exact_mod_cast hi
  exact ⟨by linarith [val.1],by linarith [val.2]⟩

theorem matrix_box_sound {A : Matrix (Fin 3) (Fin 3) ℝ} {B : Fin 3→ℝ}
    {Z : Matrix (Fin 3) (Fin 3) RationalBall} {C : Fin 3→RationalBall}
    (ha : ∀i j,(Z i j).Contains (A i j)) (hb : ∀i,(C i).Contains (B i)) :
    (traceBox Z).Contains (A 0 0+A 1 1+A 2 2) ∧ (minorBox Z C).Contains (driftEntries A B).det := by
  have tr : (traceBox Z).Contains (A 0 0+A 1 1+A 2 2) :=
    RationalBall.contains_add (RationalBall.contains_add (ha 0 0) (ha 1 1)) (ha 2 2)
  have b (i j : Fin 3) : (driftBox Z C i j).Contains (driftEntries A B i j) := by
    by_cases two : j=2
    · simpa [driftBox,driftEntries,two] using hb i
    · simp only [driftBox,driftEntries,if_neg two]
      apply subB_sound (ha i j)
      split
      · simpa using RationalBall.contains_point 1
      · simpa using RationalBall.contains_point 0
  exact ⟨tr,detB_sound b⟩

/-- Interval bounds for the full physical return on the section and its pitch-change column. -/
theorem return_bounds {A : Matrix (Fin 3) (Fin 3) ℝ} {B : Fin 3→ℝ}
    (ha : ∀i j,(sectionBounds i j).Contains (A i j)) (hb : ∀i,(pitchBounds i).Contains (B i)) :
    (17.5416867536<A 0 0+A 1 1+A 2 2 ∧ A 0 0+A 1 1+A 2 2<17.5416867537) ∧
    (33.2397940955<(driftEntries A B).det ∧ (driftEntries A B).det<33.2397940957) := by
  obtain ⟨tr,m⟩:=matrix_box_sound ha hb
  exact ⟨by convert! bounds_sound tr 17.5416867536 17.5416867537 (by decide +kernel) (by decide +kernel) using 1,
    by convert! bounds_sound m 33.2397940955 33.2397940957 (by decide +kernel) (by decide +kernel) using 1⟩

#print axioms return_bounds
end ClosedSimilarity.BernoulliReturn

