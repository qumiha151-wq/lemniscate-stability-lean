import LengthGrowth.ActualFlow.ShortCost
import LengthGrowth.ActualFlow.ShortEnds
import LengthGrowth.ActualFlow.ShortPolynomialChecks
import LengthGrowth.ActualFlow.ShortLocalTime
noncomputable section
open Real Set Polynomial
namespace LengthGrowth.RotatingFront.Short.Packed
open Matching Tail Signed

open Budget

def physical (i : ℕ) (y : VectorP) : VectorP := fun j => C (speed i) * derivative (y j)

theorem sample_deriv (i : ℕ) (y : VectorP) (s : ℝ) :
    HasDerivAt (fun r => sample y (localTime i r)) (sample (physical i y) (localTime i s)) s := by
  rw [hasDerivAt_pi]
  exact fun j => local_deriv i (y j) _ s

theorem response_deriv (i : ℕ) (w : FrameP) (s : ℝ) :
    HasDerivAt (fun r => response w (localTime i r))
      (response (fun j => physical i (w j)) (localTime i s)) s := by
  exact ((column 0).hasFDerivAt.comp_hasDerivAt s (sample_deriv i (w 0) s)).add
    ((column 1).hasFDerivAt.comp_hasDerivAt s (sample_deriv i (w 1) s))

structure Panel where
  y : VectorP
  w : FrameP
  a : ℤ
  b : ℤ

namespace Panel
variable (p : Panel)

def Y (i : ℕ) (s : ℝ) := sample p.y (localTime i s)
def W (i : ℕ) (s : ℝ) := response p.w (localTime i s)
def dY (i : ℕ) (s : ℝ) := sample (physical i p.y) (localTime i s)
def dW (i : ℕ) (s : ℝ) := response (fun j => physical i (p.w j)) (localTime i s)

structure Valid (i : ℕ) : Prop where
  nominal : Good 136 p.y
  columns : ∀ j, Good 136 (p.w j)
  frequency : p.y 4 = C (startY 4)
  direction : ∀ j, p.w j 4 = C (startW j 4)
  signed : Signed.checks i p.y
  frame : columnsFit i p.w
  sizeY : 0 ≤ p.a
  sizeW : 0 ≤ p.b
  cost : costFits i p.a p.b
  amountY : 169 * Ysquare p.y (physical i p.y) ≤ p.a^2
  amountW : 338 * Wsquare p.y p.w (fun j => physical i (p.w j)) ≤ p.b^2

def Meets (q : Panel) : Prop := evalAt p.y 1 = evalAt q.y 0 ∧
  ∀ j, evalAt (p.w j) 1 = evalAt (q.w j) 0

theorem end_meets {i : ℕ} (hi : i < 63) {q : Panel} (h : p.Meets q) :
    p.Y i (t (i+1)) = q.Y (i+1) (t (i+1)) ∧ p.W i (t (i+1)) = q.W (i+1) (t (i+1)) := by
  unfold Y W
  rw [local_one i (by omega),local_zero]
  exact ⟨sample_join h.1,response_join h.2⟩

variable {p} {i : ℕ}

theorem Valid.freq (h : p.Valid i) (v : V2) (s : ℝ) :
    p.Y i s 4 + p.W i s v 4 = initialState v 4 := by
  unfold Y W
  rw [response_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
  simp only [sample,Signed.scale,value,h.frequency,h.direction,eval₂_C,Int.coe_castRingHom]
  rw [show startY 4 = 39144488583636033607224698318675318085 by rfl,
    show startW 0 4 = -1473659*2^88 by rfl,show startW 1 4 = -181365*2^88 by rfl,
    show initialState v 4 = seedW + (-1473659 / 2^40)*v 0 + (-181365 / 2^40)*v 1 by rfl]
  norm_num [grid,seedW]
  ring

theorem Valid.rows (h : p.Valid i) (hi : i < 64) {s : ℝ} (hs : s ∈ Icc (t i) (t (i+1))) :
    SignTest i (p.Y i s) ∧ |p.Y i s 0| ≤ 12/5 ∧ Rows i (p.Y i s) :=
  Signed.checked h.signed (fun j => (h.nominal j).1) (local_range hi hs)

theorem Valid.local_data (h : p.Valid i) (hi : i < 64) {s : ℝ}
    (hs : s ∈ Icc (t i) (t (i+1))) :
    ‖p.W i s‖ ≤ Z i ∧ Residual (p.Y i s) (p.dY i s) (p.W i s) (p.dW i s) (eps i) :=
  ⟨response_norm h.columns (local_range hi hs) (bounds i hi).2.2.2.1 (columns_fit h.frame),
    residual_of_integers h.sizeY h.sizeW h.cost h.nominal (h.nominal.deriv (speed_bound i))
      h.columns (fun j => (h.columns j).deriv (speed_bound i)) h.amountY h.amountW
      (local_range hi hs)⟩

end Panel

end LengthGrowth.RotatingFront.Short.Packed

#print axioms LengthGrowth.RotatingFront.Short.Packed.Panel.Valid.local_data
