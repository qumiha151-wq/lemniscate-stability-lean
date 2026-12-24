import SolitonClassification.Spiral.CompactDeparture

/-! # Subtracting the instantaneous radial balance in the cone estimates -/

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

/-- Subtract the instantaneous balance in the first component. -/
def jet₀ (u : Jet) (h : ℝ) : Jet := ⟨u.a-h,u.b,u.c,u.d⟩
def budget (u : Jet) (h : ℝ) := (jet₀ u h).E+h^2
def remainder (u : Jet) (δ h : ℝ) := u.e δ+4*δ*h/3

theorem budget0 (u : Jet) (h : ℝ) : 0 ≤ budget u h :=
  add_nonneg (jet₀ u h).E0 (sq_nonneg _)

theorem compare (u : Jet) (h : ℝ) : (jet₀ u h).E ≤ 2*u.E+6*h^2 := by
  rw [Jet.split,Jet.split]
  simp only [jet₀]
  linarith only [sq_nonneg (u.a+h),sq_nonneg u.b,sq_nonneg u.c]

theorem products (p : X^2 ≤ 2*budget u h) :
    |X*u.a| ≤ 3*budget u h ∧ |X*u.b| ≤ 3*budget u h ∧
    |X*u.c| ≤ 3*budget u h ∧ |X*h| ≤ 3*budget u h := by
  have r := (jet₀ u h).parts
  simp only [jet₀] at r
  have y := (jet₀ u h).E0
  simp only [jet₀] at y
  unfold budget jet₀ at p ⊢
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [r.1,r.2.1,r.2.2,p,y,sq_nonneg h,sq_nonneg (u.a-2*h),
      sq_nonneg (X+u.a),sq_nonneg (X-u.a),sq_nonneg (X+u.b),sq_nonneg (X-u.b),
      sq_nonneg (X+u.c),sq_nonneg (X-u.c),sq_nonneg (X+h),sq_nonneg (X-h)]

theorem errors (i : u.Local δ) (p : X^2 ≤ 2*budget u h) :
    |X*remainder u δ h| ≤ budget u h/10^6 ∧
    |X*u.f δ| ≤ budget u h/10^6 ∧ |X*u.g δ| ≤ budget u h/10^6 := by
  obtain ⟨a,b,c,d⟩ := products p
  have k := budget0 u h
  have z : u.a^2 ≤ 1/10^9 := (u.parts.1.trans (u.EW.trans i.shell)).trans (by norm_num)
  have f (Y : ℝ) (v : |X*Y|≤3*budget u h) : |δ*(X*Y)|≤3*budget u h/10^9 := by
    rw [abs_mul,abs_of_nonneg i.slow0]
    linarith only [mul_le_mul i.slow1 v (abs_nonneg _) (by norm_num)]
  refine ⟨?_,?_,?_⟩
  · rw [show X*remainder u δ h=(4*(δ*(X*h))-δ*(X*u.a))/3 by unfold remainder Jet.e; ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith only [abs_sub (4*(δ*(X*h))) (δ*(X*u.a)),f _ a,
      show |4*(δ*(X*h))|≤4*(3*budget u h/10^9) from by
        rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
        exact mul_le_mul_of_nonneg_left (f _ d) (by norm_num),k]
  · have e := mul_le_mul z a (abs_nonneg _) (by norm_num)
    rw [show X*u.f δ= -(u.a^2*(X*u.a))/2-2*(δ*(X*u.b))/3 by unfold Jet.f; ring]
    apply (abs_sub _ _).trans
    rw [abs_div,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg _),abs_div,abs_mul (2:ℝ)]
    rw [abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith only [e,f _ b,k]
  · rw [show X*u.g δ=u.d*(X*u.a)-δ*(X*u.c) by unfold Jet.g; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith only [mul_le_mul i.d_small a (abs_nonneg _) (by norm_num),f _ c,k]

end Shift

end

/-! ## Complementary forms for the shifted growing and contracting components -/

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

def growth (u : Jet) (δ h : ℝ) :=
  2*(jet₀ u h).A+2*(jet₀ u h).u*(remainder u δ h+u.f δ+u.g δ)
def decay (u : Jet) (δ h : ℝ) :=
  let y := jet₀ u h
  (-y.Z)+2*(3*y.a-y.u)*remainder u δ h+2*(3*y.b-y.u)*u.f δ+2*(3*y.c-y.u)*u.g δ

theorem grow (i : u.Local δ) :
    2*(jet₀ u h).A-budget u h/10^4 ≤ growth u δ h := by
  obtain ⟨a,b,c⟩ := errors (h:=h) i (show (jet₀ u h).u^2 ≤ 2*budget u h by
    change (jet₀ u h).A≤_
    unfold budget
    linarith only [(jet₀ u h).AE,(jet₀ u h).E0,sq_nonneg h])
  unfold growth
  linarith only [(abs_le.mp a).1,(abs_le.mp b).1,(abs_le.mp c).1,budget0 u h]

theorem damp (i : u.Local δ) :
    decay u δ h ≤ -(jet₀ u h).Z+budget u h/10^4 := by
  have m : 2*(jet₀ u h).Z ≤ 2*budget u h := by
    unfold budget
    linarith only [(jet₀ u h).ZE,sq_nonneg h]
  obtain ⟨a,b,c⟩ := (jet₀ u h).deviations
  have j := (errors i (a.trans m)).1
  have k := (errors i (b.trans m)).2.1
  have l := (errors i (c.trans m)).2.2
  simp only [decay]
  linarith only [(abs_le.mp j).2,(abs_le.mp k).2,(abs_le.mp l).2,budget0 u h]

def plus (u : Jet) (h : ℝ) := (jet₀ u h).A-(jet₀ u h).Z/10-h^2/100
def minus (u : Jet) (h : ℝ) := (jet₀ u h).Z-(jet₀ u h).A/10-h^2/100

theorem plus_rate (i : u.Local δ) :
    2*plus u h/3 ≤ growth u δ h-decay u δ h/10+h^2*(8*δ/3)/100 := by
  have m : budget u h = (jet₀ u h).A+(jet₀ u h).Z+h^2 := rfl
  unfold plus
  linarith only [m,grow (h:=h) i,damp (h:=h) i,(jet₀ u h).A0,(jet₀ u h).Z0,
    sq_nonneg h,mul_nonneg (sq_nonneg h) i.slow0]

theorem minus_rate (i : u.Local δ) :
    decay u δ h-growth u δ h/10+h^2*(8*δ/3)/100 ≤ -(2*minus u h/3) := by
  have m : budget u h = (jet₀ u h).A+(jet₀ u h).Z+h^2 := rfl
  unfold minus
  linarith only [m,grow (h:=h) i,damp (h:=h) i,(jet₀ u h).A0,(jet₀ u h).Z0,
    sq_nonneg h,mul_le_mul_of_nonneg_left i.slow1 (sq_nonneg h)]

end Shift

end

/-! ## Exact differentiated inequalities with the forcing term canceled -/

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

variable {y : ℝ → Jet}
def shifted (y : ℝ → Jet) (b r : ℝ) := jet₀ (y r) (b*slow r)

variable (j : Rates b y r) (p₀ : 0<r)
include j p₀

theorem da : HasDerivAt (fun s => (shifted y b s).a)
    (rate r*((y r).b+remainder (y r) (slow r) (b*slow r))) r := by
  apply (j.da.sub ((slow_deriv p₀).const_mul b)).congr_deriv
  unfold remainder
  ring

theorem dA : HasDerivAt (fun s => (shifted y b s).A)
    (rate r*growth (y r) (slow r) (b*slow r)) r := by
  apply ((((da j p₀).add j.db).add j.dc).pow 2).congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,shifted,jet₀,growth,Jet.A,Jet.u,Pi.add_apply]
  ring

theorem dZ : HasDerivAt (fun s => (shifted y b s).Z)
    (rate r*decay (y r) (slow r) (b*slow r)) r := by
  have k := da j p₀
  apply ((((k.sub j.db).pow 2).add ((j.db.sub j.dc).pow 2)).add
    ((j.dc.sub k).pow 2)).congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,shifted,jet₀,decay,Jet.Z,Jet.u,Pi.sub_apply]
  ring

omit j in
theorem dh (b : ℝ) : HasDerivAt (fun s => (b*slow s)^2/100)
    (-(rate r)*((b*slow r)^2*(8*slow r/3)/100)) r := by
  apply ((((slow_deriv p₀).const_mul b).pow 2).div_const 100).congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem dplus : HasDerivAt (fun s => plus (y s) (b*slow s))
    (rate r*(growth (y r) (slow r) (b*slow r)-decay (y r) (slow r) (b*slow r)/10+
      (b*slow r)^2*(8*slow r/3)/100)) r := by
  apply (((dA j p₀).sub ((dZ j p₀).div_const 10)).sub (dh p₀ b)).congr_deriv
  ring

theorem dminus : HasDerivAt (fun s => minus (y s) (b*slow s))
    (rate r*(decay (y r) (slow r) (b*slow r)-growth (y r) (slow r) (b*slow r)/10+
      (b*slow r)^2*(8*slow r/3)/100)) r := by
  apply (((dZ j p₀).sub ((dA j p₀).div_const 10)).sub (dh p₀ b)).congr_deriv
  ring

end Shift

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Shift.compare
#print axioms ClosedSimilarity.Limits.Spiral.Shift.errors
#print axioms ClosedSimilarity.Limits.Spiral.Shift.plus_rate
#print axioms ClosedSimilarity.Limits.Spiral.Shift.minus_rate
#print axioms ClosedSimilarity.Limits.Spiral.Shift.dplus
#print axioms ClosedSimilarity.Limits.Spiral.Shift.dminus
