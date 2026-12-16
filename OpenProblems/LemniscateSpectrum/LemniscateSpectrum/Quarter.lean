import LemniscateSpectrum.Energy
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import LemniscateSpectrum.Multipliers
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import LemniscateSpectrum.Comparison

/-! The curvature profile and a sign at the antiperiodic multiplier. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace LemniscateSpectrum
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

/-- The dimensionless signed radius q=k/3 on a monotone half period.
The energy and reflection identities are consequences of the scalar
oscillator. They are included here to isolate the change of coordinates. -/
structure Profile (P : ℝ) where
  pos : 0 < P
  q : ℝ → ℝ
  p : ℝ → ℝ
  dq : ∀ x, HasDerivAt q (p x) x
  dp : ∀ x, HasDerivAt p (-q x ^ 3) x
  energy : ∀ x, 2*p x^2 = 1-q x^4
  start : q 0 = 1
  finish : q P = -1
  decreasing : ∀ x ∈ Ioo (0:ℝ) P, p x < 0
  reflection : ∀ x, q (P-x) = -q x

namespace Profile
variable {P : ℝ} (Q : Profile P)

def r (x : ℝ) := Real.sqrt ((1 + Q.q x ^ 2)/2)
def z (x : ℝ) := -Q.p x / Q.r x
def v (x : ℝ) := Q.q x * Q.r x

theorem cq : Continuous Q.q := continuous_iff_continuousAt.mpr fun x => (Q.dq x).continuousAt
theorem cp : Continuous Q.p := continuous_iff_continuousAt.mpr fun x => (Q.dp x).continuousAt

theorem r_pos (x : ℝ) : 0 < Q.r x := by unfold r; positivity

theorem r_sq (x : ℝ) : Q.r x^2 = (1+Q.q x^2)/2 := Real.sq_sqrt (by positivity)

theorem dr (x : ℝ) : HasDerivAt Q.r (Q.q x * Q.p x / (2*Q.r x)) x := by
  have k := ((((Q.dq x).pow 2).const_add 1).div_const 2).sqrt
    (by change (1+Q.q x^2)/2 ≠ 0; positivity)
  apply k.congr_deriv
  simp only [Pi.pow_apply,r]
  ring

theorem coord (x : ℝ) : Q.q x^2 = Test.u (Q.z x) := by
  have h := (Q.r_pos x).ne'
  unfold Test.u z
  rw [div_pow,neg_sq]
  field_simp
  rw [Q.r_sq]
  linarith [Q.energy x]

theorem dz (x : ℝ) : HasDerivAt Q.z (Q.v x) x := by
  have h := Q.r_pos x
  apply ((Q.dp x).neg.div (Q.dr x) h.ne').congr_deriv
  simp only [v,Pi.neg_apply]
  field_simp
  ring_nf
  rw [show Q.r x ^ 4 = (Q.r x ^ 2)^2 by ring, Q.r_sq]
  linear_combination (Q.q x/2) * Q.energy x

theorem dv (x : ℝ) : HasDerivAt Q.v (Test.accel (Q.z x)) x := by
  have h := Q.r_pos x
  apply ((Q.dq x).mul (Q.dr x)).congr_deriv
  rw [Test.accel, ← Q.coord, z]
  field_simp
  rw [Q.r_sq]
  ring

theorem v_sq (x : ℝ) : Q.v x^2 = Test.speedSq (Q.z x) := by
  rw [v, mul_pow, Q.r_sq, Test.speedSq, ←Q.coord]
  ring

theorem start_p : Q.p 0 = 0 := by
  have e := Q.energy 0
  rw [Q.start] at e
  nlinarith

theorem end_p : Q.p P = 0 := by
  have e := Q.energy P
  rw [Q.finish] at e
  nlinarith

theorem p_reflect (x : ℝ) : Q.p (P-x) = Q.p x := by
  have e := (Q.dq (P-x)).comp x ((hasDerivAt_id' x).const_sub P)
  have f : Q.q ∘ (fun r => P-r) = - Q.q := funext Q.reflection
  rw [f] at e
  have u := e.unique (Q.dq x).neg
  linarith

theorem range {x : ℝ} (hx : x ∈ Icc (0:ℝ) P) : Q.z x ∈ Icc (0:ℝ) 1 := by
  have a : Q.p x ≤ 0 := by
    rcases hx.1.eq_or_lt with h|h
    · rw [←h,Q.start_p]
    rcases hx.2.eq_or_lt with e|e
    · rw [e,Q.end_p]
    exact (Q.decreasing x ⟨h,e⟩).le
  have b := Q.coord x
  unfold Test.u at b
  exact ⟨div_nonneg (neg_nonneg.mpr a) (Q.r_pos x).le, by nlinarith [sq_nonneg (Q.q x)]⟩

/-- The quarter-period coordinate extends smoothly across the trough. -/
def cell : Cell P where
  pos := Q.pos
  U x := Q.q x ^ 2
  W x := 2 * Q.q x * Q.p x
  z := Q.z
  v := Q.v
  U_rate x := by apply ((Q.dq x).pow 2).congr_deriv;norm_num
  W_rate x := by
    apply (((Q.dq x).const_mul 2).mul (Q.dp x)).congr_deriv
    linarith [Q.energy x]
  z_rate := Q.dz
  v_rate := Q.dv
  square := Q.v_sq
  coord := Q.coord
  range _ := Q.range
  start := by simp [z,Q.start_p]
  finish := by simp [z,Q.end_p]
  left := by simp [Q.start_p]
  right := by simp [Q.end_p]
  even x := by rw [Q.reflection,neg_sq]
  odd x := by rw [Q.reflection,Q.p_reflect];ring

include Q in
theorem half_pos : 0 < P/2 := _root_.half_pos Q.pos

include Q in
theorem half_lt : P/2 < P := half_lt_self Q.pos

theorem middle : Q.q (P/2) = 0 := by
  have h := Q.reflection (P/2)
  rw [show P-P/2=P/2 by ring] at h
  linarith

end Profile

end

section

/-! A second chart on the quarter period. Only quadratic multipliers
are needed for the antiperiodic sign. -/
namespace Edge

def a (x : ℝ) := (-103*x - 20*x^2)/2
def b (x : ℝ) := (8-17*x+51*x^2)/2
def c (x : ℝ) := (-20+20*x-7*x^2)/2
def da (x : ℝ) := (-103-40*x)/2
def db (x : ℝ) := (-17+102*x)/2
def dc (x : ℝ) := (20-14*x)/2
def w (x : ℝ) := (1-x^4)/2
def pot (x : ℝ) := 153/4 + 45/4*x^4
def first (x : ℝ) := 4*(pot x - 1/2 + w x*da x - x^3*a x) - b x^2
def last (x : ℝ) := 4*(-45*x^2 + 2*b x + w x*dc x - x^3*c x) - w x*c x^2
def mixed (x : ℝ) := 4*(a x+db x) - b x*c x
def det (x : ℝ) := first x * last x - w x * mixed x^2

set_option maxHeartbeats 4600000

theorem first_start (x : ℝ) (hx : 0 ≤ x) (hm : x ≤ 1/2) :
    0 < first x := by
  have hc : 0 ≤ 1-2*x := by linarith
  have e : 4 * (first x - 1/2) =
      126 * (1-2*x)^5 +
      1372 * x^1 * (1-2*x)^4 +
      4831 * x^2 * (1-2*x)^3 +
      7872 * x^3 * (1-2*x)^2 +
      6155 * x^4 * (1-2*x)^1 +
      1870 * x^5 := by
    unfold first
    simp only [pot, w, a, b, da]
    ring
  have hn : 0 ≤ 4 * (first x - 1/2) := by
    rw [e]
    positivity
  linarith

theorem first_end (x : ℝ) (hx : 0 ≤ x) (hm : x ≤ 1/2) :
    0 < first (1-x) := by
  have hc : 0 ≤ 1-2*x := by linarith
  have e : 4 * (first (1-x) - 1/2) =
      2 * (1-2*x)^5 +
      56 * x^1 * (1-2*x)^4 +
      555 * x^2 * (1-2*x)^3 +
      1952 * x^3 * (1-2*x)^2 +
      3195 * x^4 * (1-2*x)^1 +
      1870 * x^5 := by
    unfold first
    simp only [pot, w, a, b, da]
    ring
  have hn : 0 ≤ 4 * (first (1-x) - 1/2) := by
    rw [e]
    positivity
  linarith

theorem det_start (x : ℝ) (hx : 0 ≤ x) (hm : x ≤ 1/2) :
    0 < det x := by
  have hc : 0 ≤ 1-2*x := by linarith
  have e : 4 * (det x - 1/2) =
      182 * (1-2*x)^13 +
      10308 * x^1 * (1-2*x)^12 +
      142812 * x^2 * (1-2*x)^11 +
      989660 * x^3 * (1-2*x)^10 +
      4193228 * x^4 * (1-2*x)^9 +
      11886848 * x^5 * (1-2*x)^8 +
      23643220 * x^6 * (1-2*x)^7 +
      33887930 * x^7 * (1-2*x)^6 +
      35507119 * x^8 * (1-2*x)^5 +
      27331732 * x^9 * (1-2*x)^4 +
      15346216 * x^10 * (1-2*x)^3 +
      6086792 * x^11 * (1-2*x)^2 +
      1554097 * x^12 * (1-2*x)^1 +
      193610 * x^13 := by
    unfold det first last mixed
    simp only [pot, w, a, b, c, da, db, dc]
    ring
  have hn : 0 ≤ 4 * (det x - 1/2) := by
    rw [e]
    positivity
  linarith

theorem det_end (x : ℝ) (hx : 0 ≤ x) (hm : x ≤ 1/2) :
    0 < det (1-x) := by
  have hc : 0 ≤ 1-2*x := by linarith
  have e : 4 * (det (1-x) - 1/2) =
      6 * (1-2*x)^13 +
      136 * x^1 * (1-2*x)^12 +
      1548 * x^2 * (1-2*x)^11 +
      11082 * x^3 * (1-2*x)^10 +
      59299 * x^4 * (1-2*x)^9 +
      256344 * x^5 * (1-2*x)^8 +
      880122 * x^6 * (1-2*x)^7 +
      2258706 * x^7 * (1-2*x)^6 +
      4117484 * x^8 * (1-2*x)^5 +
      5172942 * x^9 * (1-2*x)^4 +
      4410554 * x^10 * (1-2*x)^3 +
      2539208 * x^11 * (1-2*x)^2 +
      962833 * x^12 * (1-2*x)^1 +
      193610 * x^13 := by
    unfold det first last mixed
    simp only [pot, w, a, b, c, da, db, dc]
    ring
  have hn : 0 ≤ 4 * (det (1-x) - 1/2) := by
    rw [e]
    positivity
  linarith

theorem positive {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 < first x ∧ 0 < det x := by
  obtain ⟨h,k⟩ := hx
  rcases le_total x (1/2) with m | m
  · exact ⟨first_start x h m,det_start x h m⟩
  have l : 0 ≤ 1-x := by linarith
  have r : 1-x ≤ 1/2 := by linarith
  rw [←sub_sub_cancel 1 x]
  exact ⟨first_end _ l r,det_end _ l r⟩

def supplement (x v f y h : ℝ) : ℝ :=
  (w x*da x - x^3*a x)*f^2 +
  2*v*(a x+db x)*f*y +
  (2*b x+w x*dc x-x^3*c x)*y^2 +
  2*(b x*f+v*c x*y)*h

theorem nonneg {x v : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hv : v^2 = w x) (f y h : ℝ) :
    0 ≤ 4*h^2 - 45*x^2*y^2 + (pot x - 1/2)*f^2 + supplement x v f y h := by
  obtain ⟨hp,hd⟩ := positive hx
  have e : 4*(4*h^2 - 45*x^2*y^2 + (pot x-1/2)*f^2 + supplement x v f y h) =
      (4*h + b x*f + v*c x*y)^2 + first x*f^2 + 2*v*mixed x*f*y + last x*y^2 := by
    unfold supplement first last mixed
    linear_combination -(c x)^2*y^2 * hv
  have t : first x*((4*h+b x*f+v*c x*y)^2 + first x*f^2 + 2*v*mixed x*f*y + last x*y^2) =
      first x*(4*h+b x*f+v*c x*y)^2 + (first x*f+v*mixed x*y)^2 + det x*y^2 := by
    unfold det
    linear_combination -(mixed x)^2*y^2 * hv
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<4)
  apply nonneg_of_mul_nonneg_right _ hp
  rw [e,t]
  positivity

end Edge

end

section

namespace Profile
variable {P : ℝ} (Q : Profile P)

theorem falling : StrictAntiOn Q.q (Icc (0:ℝ) P) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) Q.cq.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(Q.dq x).deriv]
  exact Q.decreasing x hx

theorem left_range {x : ℝ} (hx : x ∈ Icc (0:ℝ) (P/2)) : Q.q x ∈ Icc (0:ℝ) 1 := by
  have k := Q.falling.antitoneOn
  have e : x ∈ Icc (0:ℝ) P := ⟨hx.1,hx.2.trans Q.half_lt.le⟩
  constructor
  · rw [←Q.middle]
    exact k e ⟨Q.half_pos.le,Q.half_lt.le⟩ hx.2
  · rw [←Q.start]
    exact k (left_mem_Icc.mpr Q.pos.le) e hx.1

theorem left_pos {x : ℝ} (hx : x ∈ Ico (0:ℝ) (P/2)) : 0 < Q.q x := by
  rw [← Q.middle]
  exact Q.falling ⟨hx.1,(hx.2.trans Q.half_lt).le⟩
    ⟨Q.half_pos.le,Q.half_lt.le⟩ hx.2

open Edge

def tip (x f y h j : ℝ) : ℝ :=
  Q.cell.raw x f y h j + (Q.p x*a (Q.q x)*f^2 + 2*b (Q.q x)*f*y + Q.p x*c (Q.q x)*y^2)

variable {f y h j : ℝ → ℝ} {x : ℝ}

theorem tip_deriv {l : ℝ} (df : HasDerivAt f (y x) x) (dy : HasDerivAt y (h x) x)
    (dh : HasDerivAt h (j x) x) (dj : HasDerivAt j l x) :
    HasDerivAt (fun t => Q.tip t (f t) (y t) (h t) (j t))
      (f x * Q.cell.realOp x (f x) (y x) (h x) l +
        (4*h x^2 - 45*Q.q x^2*y x^2 + pot (Q.q x)*f x^2) +
        supplement (Q.q x) (Q.p x) (f x) (y x) (h x)) x := by
  have d := Q.dq x
  have v : Q.p x ^ 2 = w (Q.q x) := by unfold w;linarith [Q.energy x]
  have a₁ : HasDerivAt (fun r => a (Q.q r)) (da (Q.q x)*Q.p x) x := by
    apply (((d.const_mul (-103)).sub ((d.pow 2).const_mul 20)).div_const 2).congr_deriv
    unfold da;ring
  have b₁ : HasDerivAt (fun r => b (Q.q r)) (db (Q.q x)*Q.p x) x := by
    apply ((((d.const_mul 17).const_sub 8).add ((d.pow 2).const_mul 51)).div_const 2).congr_deriv
    unfold db;ring
  have c₁ : HasDerivAt (fun r => c (Q.q r)) (dc (Q.q x)*Q.p x) x := by
    apply ((((d.const_mul 20).const_add (-20)).sub ((d.pow 2).const_mul 7)).div_const 2).congr_deriv
    unfold dc;ring
  have f₁ := ((Q.dp x).mul a₁).mul (df.pow 2)
  have f₂ := ((b₁.const_mul 2).mul df).mul dy
  have f₃ := ((Q.dp x).mul c₁).mul (dy.pow 2)
  have g := Q.cell.raw_deriv df dy dh dj
  apply (g.add ((f₁.add f₂).add f₃)).congr_deriv
  have u : Q.cell.U x = Q.q x ^ 2 := rfl
  rw [u,Test.potential,←Q.cell.coord,u]
  simp only [supplement, Pi.pow_apply,Pi.mul_apply,pot]
  linear_combination (da (Q.q x)*f x^2+dc (Q.q x)*y x^2)*v

end Profile

end

section

namespace Profile
open Edge
variable {P : ℝ} (Q : Profile P)

theorem quarter_sign (f y h j l : ℝ → ℝ) (df : ∀ x, HasDerivAt f (y x) x)
    (dy : ∀ x, HasDerivAt y (h x) x) (dh : ∀ x, HasDerivAt h (j x) x)
    (dj : ∀ x, HasDerivAt j (l x) x) (cl : Continuous l)
    (eq : ∀ x ∈ Icc (0:ℝ) (P/2), Q.cell.realOp x (f x) (y x) (h x) (l x) = 0)
    (f₀ : f 0 = 0) (y₀ : y 0 = 1) (y₁ : y (P/2) = 0) (j₁ : j (P/2) = 0) :
    h 0 < 0 := by
  let L := fun x => Q.tip x (f x) (y x) (h x) (j x)
  let D := fun x => f x * Q.cell.realOp x (f x) (y x) (h x) (l x) +
        (4*h x^2 - 45*Q.q x^2*y x^2 + pot (Q.q x)*f x^2) +
        supplement (Q.q x) (Q.p x) (f x) (y x) (h x)
  have diff (x : ℝ) : HasDerivAt L (D x) x := Q.tip_deriv (df x) (dy x) (dh x) (dj x)
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun x => (dy x).continuousAt
  have ch : Continuous h := continuous_iff_continuousAt.mpr fun x => (dh x).continuousAt
  have cq := Q.cq
  have cp := Q.cp
  have cd : Continuous D := by
    unfold D Cell.realOp cell supplement pot a b c da db dc w
    fun_prop
  have start : L 0 = 4*h 0 := by
    simp [L,tip,Cell.raw,cell,f₀,y₀,Q.start_p]
  have fin : L (P/2) = 0 := by
    simp [L,tip,Cell.raw,cell,Q.middle,y₁,j₁,a]
  have order (x : ℝ) (hx : x ∈ Icc (0:ℝ) (P/2)) : f x^2/2 ≤ D x := by
    have hp : Q.p x^2 = w (Q.q x) := by unfold w; linarith [Q.energy x]
    have e := Edge.nonneg (Q.left_range hx) hp (f x) (y x) (h x)
    unfold D
    rw [eq x hx]
    linarith
  have nz : ∃ x ∈ Icc (0:ℝ) (P/2), f x ≠ 0 := by
    by_contra! m
    have g : HasDerivWithinAt f 0 (Icc 0 (P/2)) 0 :=
      (hasDerivWithinAt_const 0 (Icc 0 (P/2)) (0:ℝ)).congr m f₀
    have u := uniqueDiffOn_Icc Q.half_pos 0 (left_mem_Icc.mpr Q.half_pos.le)
    have e := ((df 0).hasDerivWithinAt.derivWithin u).symm.trans (g.derivWithin u)
    exact one_ne_zero (y₀.symm.trans e)
  have int : 0 < ∫ x in (0:ℝ)..(P/2), D x := by
    apply intervalIntegral.integral_pos Q.half_pos cd.continuousOn
    · exact fun x hx => le_trans (by positivity) (order x (Ioc_subset_Icc_self hx))
    · obtain ⟨x,hx,e⟩ := nz
      exact ⟨x,hx,lt_of_lt_of_le (by positivity) (order x hx)⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => diff x)
    (cd.intervalIntegrable 0 (P/2)),fin,start] at int
  linarith

end Profile

end

section

namespace Profile
variable {P : ℝ} (Q : Profile P) {X : Jet}

/-- A direct sign at the real antiperiodic boundary. Only the real
part is needed on the quarter period. -/
theorem opposite (s : Q.cell.Shot (-1) 0 X) : 0 < (X.jump P (-1)).re := by
  have unit : ‖(-1:ℂ)‖ = 1 := by norm_num
  have b := s.flip unit
  rw [map_zero] at b
  have e := b.unique s unit (by norm_num)
  obtain ⟨e₀,_,e₂,_⟩ := e 0 (left_mem_Icc.mpr Q.pos.le)
  obtain ⟨_,e₁,_,e₃⟩ := e (P/2) ⟨Q.half_pos.le,Q.half_lt.le⟩
  simp only [Jet.flip,sub_zero,neg_neg,one_mul,s.seam.m0,neg_one_mul,map_neg] at e₀ e₂
  simp only [Jet.flip,show P-P/2=P/2 by ring,neg_one_mul] at e₁ e₃
  have f₀ : (X.f 0).re = 0 := by
    have u := congrArg Complex.re e₀
    simp only [Complex.neg_re,Complex.conj_re] at u
    linarith
  have y₁ : (X.y (P/2)).re = 0 := by
    have u := congrArg Complex.re e₁
    simp only [Complex.neg_re,Complex.conj_re] at u
    linarith
  have j₁ : (X.j (P/2)).re = 0 := by
    have u := congrArg Complex.re e₃
    simp only [Complex.neg_re,Complex.conj_re] at u
    linarith
  have v : (X.h 0).re < 0 := by
    refine Q.quarter_sign (fun x => (X.f x).re) (fun x => (X.y x).re) (fun x => (X.h x).re)
      (fun x => (X.j x).re) (fun x => (X.l x).re) (fun x => Cell.real_deriv (s.smooth.df x))
      (fun x => Cell.real_deriv (s.smooth.dy x)) (fun x => Cell.real_deriv (s.smooth.dh x))
      (fun x => Cell.real_deriv (s.smooth.dj x)) (Complex.continuous_re.comp s.smooth.cl)
      ?_ f₀ (by rw [s.slope,Complex.one_re]) y₁ j₁
    intro x hx
    rw [← (Q.cell.components X x).1,s.eqn x ⟨hx.1,hx.2.trans Q.half_lt.le⟩,zero_mul,
      Complex.zero_re]
  have k := congrArg Complex.re e₂
  rw [Complex.conj_re] at k
  simp only [Jet.jump,map_neg,map_one,neg_one_mul,Complex.sub_re,Complex.neg_re]
  linarith

end Profile

end

end LemniscateSpectrum
