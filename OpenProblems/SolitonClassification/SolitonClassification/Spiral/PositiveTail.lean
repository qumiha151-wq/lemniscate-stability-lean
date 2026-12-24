import SolitonClassification.Spiral.ShiftedEnergy

/-! # A single positive-curvature estimate up to the moving departure scale -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

open Ray (topHeight)
variable {d : Family L A q K a b}

open Ray (Jet rate slow fade)
variable {σ ε δ M : ℝ}

namespace Shift
variable {u : Jet} {h X : ℝ}

def sum (w : Arc L A q K) (s : ℝ) := (jet w.x s).u-w.b*slow s
def expanding (w : Arc L A q K) (s : ℝ) := plus (jet w.x s) (w.b*slow s)
def contracting (w : Arc L A q K) (s : ℝ) := minus (jet w.x s) (w.b*slow s)

theorem rises (i : r ∈ Icc L w.R) (j : s ∈ Icc r w.R) :
    expanding w r ≤ expanding w s * fade r s^2 := by
  have f := Ray.rises (f:=fun t => expanding w t * fade r t^2) j.1 (by
    intro t k
    have y : t∈Icc L w.R := ⟨i.1.trans k.1,k.2.trans j.2⟩
    have g : 0<t := by linarith only [w.box.one,y.1]
    refine ⟨_,(dplus (jet_rates w.x g) g).mul ((Ray.fade_right r t).pow 2),?_⟩
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,rate]
    have m := mul_le_mul_of_nonneg_right (plus_rate (h:=w.b*slow t) (w.strip.region y))
      (by positivity : 0 ≤ 3*t^3*fade r t^2)
    linarith only [m])
  simpa using f

theorem falls (i : r ∈ Icc L w.R) :
    contracting w r ≤ contracting w L * fade L r^2 := by
  have f := Ray.falls (f:=fun t => contracting w t * fade t r^2) i.1 (by
    intro t k
    have y : t∈Icc L w.R := ⟨k.1,k.2.trans i.2⟩
    have g : 0<t := by linarith only [w.box.one,k.1]
    refine ⟨_,(dminus (jet_rates w.x g) g).mul ((Ray.fade_left t r).pow 2),?_⟩
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,rate]
    have m := mul_le_mul_of_nonneg_right (minus_rate (h:=w.b*slow t) (w.strip.region y))
      (by positivity : 0 ≤ 3*t^3*fade t r^2)
    linarith only [m])
  simpa using f

theorem sum_eq : (jet₀ u h).u = u.u-h := by unfold jet₀ Jet.u; simp; ring

theorem final_pos (w : Arc L A q K) : 0 < sum w w.R := by
  have y : slow w.R ≤ 1 := div_le_self zero_le_one (one_le_pow₀ w.rn)
  have p := w.pos
  have h := mul_le_mul_of_nonneg_right (le_abs_self w.b) (show 0≤slow w.R by
    unfold slow; positivity)
  rw [sum,w.mark.tip]
  linarith only [h,w.strip.speed,w.box.height,mul_le_of_le_one_right (abs_nonneg w.b) y]

theorem no_negative (i : r ∈ Icc L w.R) (p : 0<expanding w r) : 0<sum w r := by
  have c : ContinuousOn (sum w) (Icc r w.R) := by
    intro t j
    have m : 0<t := by linarith only [w.box.one,i.1,j.1]
    exact ((jet_rates w.x m).du.sub ((slow_deriv m).const_mul w.b)).continuousAt.continuousWithinAt
  by_contra! j
  obtain ⟨s,y,g⟩ := intermediate_value_Icc i.2 c (show (0:ℝ) ∈ Icc _ _ from ⟨j,(final_pos w).le⟩)
  have v := pos_of_mul_pos_left (p.trans_le (rises i y)) (sq_nonneg _)
  rw [expanding,plus,Jet.A,sum_eq,show (jet w.x s).u-w.b*slow s=0 from g] at v
  linarith only [v,(jet₀ (jet w.x s) (w.b*slow s)).Z0,sq_nonneg (w.b*slow s)]

end Shift

end

/-! ## The forbidden sign at a point with nonpositive curvature -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

open Ray (topHeight)
variable {d : Family L A q K a b}

open Ray (Jet rate slow fade)
variable {σ ε δ M : ℝ}

namespace Shift
variable {u : Jet} {h X : ℝ}

theorem negative (i : u.a ≤ 0) (p : 0<h) (v : minus u h ≤ h^2/100) :
    0 < plus u h ∧ u.u-h < 0 := by
  let y := jet₀ u h
  have k : y.a ≤ -h := by change u.a-h≤ -h; linarith only [i]
  have m : h^2 ≤ y.a^2 := by nlinarith only [k,p]
  have g : y.Z ≤ y.A/10+h^2/50 := by
    change y.Z-y.A/10-h^2/100 ≤ _ at v
    linarith only [v]
  have e : y.A=y.u^2 := rfl
  have j := y.deviations.1
  have f : h^2 < y.A := by
    linarith only [j,m,g,e,sq_nonneg (3*y.a-2*y.u),sq_pos_of_pos p]
  constructor
  · change 0 < y.A-y.Z/10-h^2/100
    linarith only [f,g,sq_nonneg h]
  · rw [←sum_eq]
    change y.u < 0
    by_contra! a
    have d : y.a≤0 := by linarith only [k,p]
    linarith only [m,j,f,g,e,mul_nonpos_of_nonpos_of_nonneg d a,sq_nonneg h]

theorem positive (b₀ : 0<w.b) (i : r ∈ Icc L w.R)
    (v : contracting w r ≤ (w.b*slow r)^2/100) : 0 < w.x.k (r^3) := by
  have m : 0<r := by linarith only [w.box.one,i.1]
  by_contra! e
  have a : (jet w.x r).a≤0 := div_nonpos_of_nonpos_of_nonneg e m.le
  obtain ⟨p,h⟩ := negative (h:=w.b*slow r) a (by unfold slow; positivity) v
  exact h.not_ge (no_negative i p).le

end Shift

end

/-! ## One tail estimate independent of rotation and of the departure radius -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

open Ray (topHeight)
variable {d : Family L A q K a b}

open Ray (Jet rate slow fade)
variable {σ ε δ M : ℝ}

namespace Shift
variable {u : Jet} {h X : ℝ}

def cost (L K : ℝ) := 20*(ratioCap L*K)^2 + 6

theorem start (b₀ : 0<w.b) (j : w.size ≤ w.b*ratioCap L) :
    contracting w L ≤ cost L K*w.b^2 := by
  have i : 0<L := by linarith only [w.box.one]
  have y : slow L ≤ 1 := div_le_self zero_le_one (one_le_pow₀ w.box.one)
  have h : 0≤slow L := by unfold slow; positivity
  have v : (w.b*slow L)^2 ≤ w.b^2 :=
    pow_le_pow_left₀ (mul_nonneg b₀.le h) (mul_le_of_le_one_right b₀.le y) _
  have a := pow_le_pow_left₀ w.error0 (mul_le_mul_of_nonneg_right j w.box.factor.le :
    w.error ≤ w.b*ratioCap L*K) 2
  let z := jet₀ (jet w.x L) (w.b*slow L)
  have x : contracting w L ≤ z.E := by
    change z.Z-z.A/10-(w.b*slow L)^2/100 ≤ _
    linarith only [z.ZE,z.A0,sq_nonneg (w.b*slow L)]
  refine x.trans ((compare _ _).trans ?_)
  unfold cost
  linarith only [a,v,(jet w.x L).EW.trans w.entry]

theorem tail (L K : ℝ) : ∃ M : ℝ, L≤M ∧ ∀ r, M≤r →
    cost L K*fade L r^2 ≤ slow r^2/100 := by
  have l := ((fourth_fade L).pow 2).const_mul (cost L K)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at l
  obtain ⟨u,k⟩ := eventually_atTop.1 (l.eventually_le_const (by norm_num : (0:ℝ)<1/100))
  refine ⟨max L (max 1 u),le_max_left _ _,?_⟩
  intro r i
  obtain ⟨n,y⟩ := max_le_iff.mp ((le_max_right _ _).trans i)
  have p : 0<r := zero_lt_one.trans_le n
  have f := k r y
  unfold slow
  field_simp
  linarith only [f]

theorem late (b₀ : 0<w.b) (j : w.size ≤ w.b*ratioCap L)
    (i : r ∈ Icc L w.R) (m : cost L K*fade L r^2 ≤ slow r^2/100) :
    0 < w.x.k (r^3) := by
  refine positive b₀ i ((falls i).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right (start b₀ j) (sq_nonneg (fade L r)),
    mul_le_mul_of_nonneg_right m (sq_nonneg w.b)]

end Shift

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Shift.rises
#print axioms ClosedSimilarity.Limits.Spiral.Shift.falls
#print axioms ClosedSimilarity.Limits.Spiral.Shift.no_negative
#print axioms ClosedSimilarity.Limits.Spiral.Shift.negative
#print axioms ClosedSimilarity.Limits.Spiral.Shift.positive
#print axioms ClosedSimilarity.Limits.Spiral.Shift.start
#print axioms ClosedSimilarity.Limits.Spiral.Shift.tail
#print axioms ClosedSimilarity.Limits.Spiral.Shift.late
