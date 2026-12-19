import SolitonClassification.OneTurn.Transition

/-! # Dual testing on the curvature which opposes the turn -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open ClosedSimilarity.Turning
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.OneTurn


open Minimum
variable {d l t L s : ℝ} {k v A w : ℝ → ℝ}

/-- The force paired against an arbitrary scalar test. -/
def test (k A w : ℝ → ℝ) :=
  4*av (fun r => w r*force k A r)-rms k^2*av (fun r => w r*k r)

theorem young (j : Jet k v A) (b : ball k A) (cw : Continuous w)
    (ht : 0 < rms k) (s : ℝ) :
    2*s*test k A w ≤ s^2*rms k^4+rms k^2*av (fun r => w r^2) := by
  have z := dual_ball j.ck j.ca cw b
  rw [rsq w] at z
  apply le_of_mul_le_mul_left _ (pow_pos ht 4)
  unfold test
  have u := sq_nonneg (4*av (fun r => w r*force k A r)
    -rms k^2*av (fun r => w r*k r)-s*rms k^4)
  linarith only [z,u]

theorem Control.dip_test (f : Control k l d) (j : Jet k v A) :
    R d*av (slopeMass k A)+rms k^2*av (fun t => dip k t^2) ≤ test k A (dip k) := by
  have ca := j.ca
  have c := dip_c j.ck
  have i (r : ℝ) :
      dip k r*force k A r=slopeMass k A r-(1/2)*dip k r^4 := by
    rw [slopeMass,force]
    rcases le_total 0 (k r) with e|e
    · rw [dip_zero e];ring
    rw [dip_eq e];ring
  have u (r : ℝ) : dip k r*k r= -(dip k r^2) := by
    rcases le_total 0 (k r) with e|e
    · rw [dip_zero e];ring
    rw [dip_eq e];ring
  rw [test,av_eq i,av_sub (slopeMass_c j) (by fun_prop),av_sm,av_eq u,av_neg,R]
  linarith only [f.fourth j]

theorem Control.q_bound (f : Control k l d) (j : Jet k v A) (b : ball k A)
    (ht : 0 < rms k) (cap : rms k ≤ 2) :
    R d*av (slopeMass k A) ≤ 4 := by
  have u := young j b (dip_c j.ck) ht (1/2)
  linarith only [f.dip_test j,u,pow_le_pow_left₀ ht.le cap 4]

theorem linear_test (j : Jet k v A) (m : av k=1) (t L : ℝ) :
    test k A (fun r => t+L*dip k r) =
    t*(2*av (fun r => k r^3)-rms k^2)+L*test k A (dip k) := by
  have ck := j.ck
  have cd := dip_c ck
  have ca := j.ca
  have cf := force_c ck ca
  have e (r : ℝ) : force k A r=A r+(1/2)*k r^3 := by rw [force];ring
  have mean : av (force k A)=(1/2)*av (fun r => k r^3) := by
    rw [av_eq e,av_add ca (by fun_prop),av_sm,av_int j.pv j.dv ca,zero_add]
  have p (g : ℝ → ℝ) (cg : Continuous g) :
      av (fun r => (t+L*dip k r)*g r) = t*av g+L*av (fun r => dip k r*g r) := by
    rw [av_eq (f:=fun r => (t+L*dip k r)*g r)
      (g:=fun r => t*g r+L*(dip k r*g r)) (by intro r;ring),
      av_add (by fun_prop) (by fun_prop),av_sm,av_sm]
  rw [test,test,p _ cf,p _ ck,m,mean]
  ring

theorem Control.mixed (f : Control k l d) (j : Jet k v A) (b : ball k A)
    (m : av k=1) (ht : 0 < t) (e : rms k=t)
    (hl : 0 ≤ L) (hs : 0 < s) :
    2*s*(t*(2*av (fun r => k r^3)-t^2)+
      L*(R d*av (slopeMass k A)+t^2*av (fun r => dip k r^2))) ≤
      s^2*t^4+t^2*(t^2+2*t*L*av (dip k)+L^2*av (fun r => dip k r^2)) := by
  have cd := dip_c j.ck
  have w : Continuous (fun r => t+L*dip k r) := by fun_prop
  have y := young j b w (e.symm ▸ ht) s
  have i (r : ℝ) : (t+L*dip k r)^2=t^2+2*t*L*dip k r+L^2*dip k r^2 := by ring
  rw [linear_test j m,e,av_eq i,av_add (by fun_prop) (by fun_prop),
    av_add continuous_const (by fun_prop),av_sm,av_sm,av_c] at y
  apply le_trans _ y
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hl
  rw [←e];exact f.dip_test j

theorem positive_cubic (ck : Continuous k) (m : av k=1) (r : ℝ) :
    2*r*(rms k^2-av (fun t => dip k t^2))-r^2*(1+av (dip k)) ≤
      av (fun t => hill k t^3) := by
  have ch := hill_c ck
  have cd := dip_c ck
  have s : av (fun t => hill k t^2)=rms k^2-av (fun t => dip k t^2) := by
    rw [rsq,←av_sub (by fun_prop) (by fun_prop)]
    apply av_eq
    intro t
    rcases le_total 0 (k t) with u|u
    · rw [hill_eq u,dip_zero u];ring
    rw [hill_zero u,dip_eq u];ring
  rw [←s,←hill_avg ck m,←av_sm,←av_sm,←av_sub (by fun_prop) (by fun_prop)]
  apply av_le (by fun_prop) (by fun_prop)
  intro t
  linarith only [mul_nonneg (hill_nn k t) (sq_nonneg (hill k t-r))]

theorem Control.negative_cubic {α : ℝ} (f : Control k l d) (j : Jet k v A)
    (ha : 0 < α) (t : ℝ) :
    2*t*av (fun r => dip k r^3) ≤
      α*av (slopeMass k A)+(9*d^2/α)*t^2*av (fun r => dip k r^2) := by
  have c := dip_c j.ck
  have h := av_cs (g:=fun r => dip k r^2) c (by fun_prop)
  simp only [show ∀ r,dip k r*(dip k r)^2=dip k r^3 from fun r => by ring,
    show ∀ r,(dip k r^2)^2=dip k r^4 from fun r => by ring] at h
  have nn := av_nn (fun r => sq_nonneg (dip k r))
  have p := h.trans (mul_le_mul_of_nonneg_left (f.fourth j) nn)
  have g := f.deriv_nn j
  have i : (α*t*av (fun r => dip k r^3))^2 ≤
      (α^2*av (slopeMass k A))*(9*d^2*t^2*av (fun r => dip k r^2)) := by
    linarith only [mul_le_mul_of_nonneg_left p (sq_nonneg (α*t))]
  field_simp [ha]
  have u := mul_nonneg (sq_nonneg α) g
  have v := mul_nonneg (sq_nonneg d) (mul_nonneg (sq_nonneg t) nn)
  by_contra! r
  have w := pow_lt_pow_left₀ r (by linarith only [u,v]) (show (2:ℕ)≠0 by decide)
  linarith only [w,i,sq_nonneg (α^2*av (slopeMass k A)-9*d^2*t^2*av (fun r => dip k r^2))]

end ClosedSimilarity.OneTurn

#print axioms ClosedSimilarity.OneTurn.young
#print axioms ClosedSimilarity.OneTurn.Control.q_bound
#print axioms ClosedSimilarity.OneTurn.Control.mixed
#print axioms ClosedSimilarity.OneTurn.positive_cubic
#print axioms ClosedSimilarity.OneTurn.Control.negative_cubic
