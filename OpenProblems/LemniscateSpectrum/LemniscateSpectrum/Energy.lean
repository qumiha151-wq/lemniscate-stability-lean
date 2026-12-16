import LemniscateSpectrum.Multipliers
import Mathlib.Analysis.Complex.RealDeriv

/-! Complex jets, boundary flux and the two coercive estimates. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace LemniscateSpectrum
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

/-- One half-period of the curvature, hence a whole period of the
coefficients. The functions z,v parametrize the two cubic multipliers. -/
structure Cell (P : ℝ) where
  pos : 0 < P
  U : ℝ → ℝ
  W : ℝ → ℝ
  z : ℝ → ℝ
  v : ℝ → ℝ
  U_rate : ∀ x, HasDerivAt U (W x) x
  W_rate : ∀ x, HasDerivAt W (1-3*U x^2) x
  z_rate : ∀ x, HasDerivAt z (v x) x
  v_rate : ∀ x, HasDerivAt v (Test.accel (z x)) x
  square : ∀ x, v x^2 = Test.speedSq (z x)
  coord : ∀ x, U x = Test.u (z x)
  range : ∀ x ∈ Icc (0:ℝ) P, z x ∈ Icc (0:ℝ) 1
  start : z 0 = 0
  finish : z P = 0
  left : W 0 = 0
  right : W P = 0
  even : ∀ x, U (P-x) = U x
  odd : ∀ x, W (P-x) = -W x

namespace Cell

variable {P : ℝ} (C : Cell P)

def realOp (x f y h l : ℝ) : ℝ :=
  -4*l - 45*C.U x*h - 75/2*C.W x*y - (69/2+45/2*C.U x^2)*f

def raw (x f y h j : ℝ) : ℝ :=
  -4*f*j + 4*y*h - 45*C.U x*f*y + 15/4*C.W x*f^2

def flux (t : Test) (x f y h j : ℝ) : ℝ :=
  C.raw x f y h j + t.correction (C.z x) (C.v x) f y

theorem raw_deriv {x l : ℝ} {f y h j : ℝ → ℝ}
    (df : HasDerivAt f (y x) x) (dy : HasDerivAt y (h x) x)
    (dh : HasDerivAt h (j x) x) (dj : HasDerivAt j l x) :
    HasDerivAt (fun r => C.raw r (f r) (y r) (h r) (j r))
      (f x * C.realOp x (f x) (y x) (h x) l +
        (4*h x^2 - 45*C.U x*y x^2 + Test.potential (C.z x)*f x^2)) x := by
  have a := (df.const_mul (-4)).mul dj
  have b := (dy.const_mul 4).mul dh
  have d := (((C.U_rate x).const_mul 45).mul df).mul dy
  have e := ((C.W_rate x).const_mul (15/4)).mul (df.pow 2)
  apply (((a.add b).sub d).add e).congr_deriv
  simp only [Pi.pow_apply, Pi.mul_apply, realOp, Test.potential, C.coord]
  ring

theorem flux_deriv (t : Test) {x l : ℝ} {f y h j : ℝ → ℝ}
    (df : HasDerivAt f (y x) x) (dy : HasDerivAt y (h x) x)
    (dh : HasDerivAt h (j x) x) (dj : HasDerivAt j l x) :
    HasDerivAt (fun r => C.flux t r (f r) (y r) (h r) (j r))
      (f x * (C.realOp x (f x) (y x) (h x) l - t.bound*f x) +
        t.quadratic (C.z x) (C.v x) (f x) (y x) (h x)) x := by
  have a := C.raw_deriv df dy dh dj
  have b := t.correction_deriv (C.z_rate x) (C.v_rate x) (C.square x) df dy
  apply (a.add b).congr_deriv
  simp only [Test.change, Test.quadratic, C.coord]
  ring

end Cell

end

section

/-- A complex scalar and its first four derivatives. -/
structure Jet where
  f : ℝ → ℂ
  y : ℝ → ℂ
  h : ℝ → ℂ
  j : ℝ → ℂ
  l : ℝ → ℂ

namespace Jet
variable (X Y : Jet)

structure Smooth : Prop where
  df : ∀ x, HasDerivAt X.f (X.y x) x
  dy : ∀ x, HasDerivAt X.y (X.h x) x
  dh : ∀ x, HasDerivAt X.h (X.j x) x
  dj : ∀ x, HasDerivAt X.j (X.l x) x
  cl : Continuous X.l

structure Matches (P : ℝ) (ζ : ℂ) : Prop where
  m0 : X.f P = ζ * X.f 0
  m1 : X.y P = ζ * X.y 0
  m3 : X.j P = ζ * X.j 0

/-- A possible jump in the second derivative. It vanishes on actual modes. -/
def jump (P : ℝ) (ζ : ℂ) := conj ζ * X.h P - X.h 0

def Nonzero (P : ℝ) : Prop := ∃ x ∈ Icc (0:ℝ) P, X.f x ≠ 0

def lin (a b : ℂ) : Jet where
  f x := a * X.f x + b * Y.f x
  y x := a * X.y x + b * Y.y x
  h x := a * X.h x + b * Y.h x
  j x := a * X.j x + b * Y.j x
  l x := a * X.l x + b * Y.l x

variable {X Y} {P : ℝ} {ζ : ℂ}

theorem Smooth.cf (s : X.Smooth) : Continuous X.f := continuous_iff_continuousAt.mpr
  fun x => (s.df x).continuousAt

theorem Smooth.cy (s : X.Smooth) : Continuous X.y := continuous_iff_continuousAt.mpr
  fun x => (s.dy x).continuousAt

theorem Smooth.ch (s : X.Smooth) : Continuous X.h := continuous_iff_continuousAt.mpr
  fun x => (s.dh x).continuousAt

theorem Smooth.cj (s : X.Smooth) : Continuous X.j := continuous_iff_continuousAt.mpr
  fun x => (s.dj x).continuousAt

theorem Smooth.lin (s : X.Smooth) (t : Y.Smooth) (a b : ℂ) : (X.lin Y a b).Smooth :=
  ⟨fun x => ((s.df x).const_mul a).add ((t.df x).const_mul b),
   fun x => ((s.dy x).const_mul a).add ((t.dy x).const_mul b),
   fun x => ((s.dh x).const_mul a).add ((t.dh x).const_mul b),
   fun x => ((s.dj x).const_mul a).add ((t.dj x).const_mul b),
   (continuous_const.mul s.cl).add (continuous_const.mul t.cl)⟩

theorem Matches.lin (s : X.Matches P ζ) (t : Y.Matches P ζ) (a b : ℂ) :
    (X.lin Y a b).Matches P ζ := by
  constructor <;> simp only [Jet.lin,s.m0,s.m1,s.m3,t.m0,t.m1,t.m3] <;> ring

theorem jump_lin (X Y : Jet) (a b : ℂ) :
    (X.lin Y a b).jump P ζ = a * X.jump P ζ + b * Y.jump P ζ := by
  unfold jump lin
  ring

end Jet

namespace Cell
variable {P : ℝ} (C : Cell P)

/-- Complex form of the normalized normal linearization. -/
def op (X : Jet) (x : ℝ) : ℂ :=
  -4*X.l x - 45*C.U x*X.h x - 75/2*C.W x*X.y x -
    (69/2+45/2*(C.U x:ℂ)^2)*X.f x

theorem op_lin (X Y : Jet) (a b : ℂ) (x : ℝ) :
    C.op (X.lin Y a b) x = a * C.op X x + b * C.op Y x := by
  simp only [op, Jet.lin]
  ring

theorem op_cont {X : Jet} (s : X.Smooth) : Continuous (C.op X) := by
  have cu := continuous_iff_continuousAt.mpr fun x => (C.U_rate x).continuousAt
  have cw := continuous_iff_continuousAt.mpr fun x => (C.W_rate x).continuousAt
  have cf := s.cf
  have ch := s.ch
  have cy := s.cy
  have cl := s.cl
  unfold op
  fun_prop

end Cell

end

section

namespace Cell
variable {P : ℝ} (C : Cell P)

theorem components (X : Jet) (x : ℝ) :
    (C.op X x).re = C.realOp x (X.f x).re (X.y x).re (X.h x).re (X.l x).re ∧
    (C.op X x).im = C.realOp x (X.f x).im (X.y x).im (X.h x).im (X.l x).im := by
  have id : C.op X x = ((-4:ℝ):ℂ)*X.l x - ((45*C.U x:ℝ):ℂ)*X.h x -
      ((75/2*C.W x:ℝ):ℂ)*X.y x - ((69/2+45/2*C.U x^2:ℝ):ℂ)*X.f x := by
    unfold op
    push_cast
    ring
  rw [id]
  simp [realOp, Complex.mul_re, Complex.mul_im, pow_two]

theorem real_deriv {f : ℝ → ℂ} {a : ℂ} {x : ℝ} (d : HasDerivAt f a x) :
    HasDerivAt (fun y => (f y).re) a.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x d

theorem imag_deriv {f : ℝ → ℂ} {a : ℂ} {x : ℝ} (d : HasDerivAt f a x) :
    HasDerivAt (fun y => (f y).im) a.im x :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt x d

def total (t : Test) (X : Jet) (x : ℝ) : ℝ :=
  C.flux t x (X.f x).re (X.y x).re (X.h x).re (X.j x).re +
  C.flux t x (X.f x).im (X.y x).im (X.h x).im (X.j x).im

def value (t : Test) (X : Jet) (x : ℝ) : ℝ :=
  (conj (X.f x) * C.op X x).re - t.bound * Complex.normSq (X.f x)

def surplus (t : Test) (X : Jet) (x : ℝ) : ℝ :=
  t.quadratic (C.z x) (C.v x) (X.f x).re (X.y x).re (X.h x).re +
  t.quadratic (C.z x) (C.v x) (X.f x).im (X.y x).im (X.h x).im

variable {X : Jet}

theorem total_deriv (t : Test) (s : X.Smooth) (x : ℝ) :
    HasDerivAt (C.total t X) (C.value t X x + C.surplus t X x) x := by
  have a := C.flux_deriv t (f:=fun r => (X.f r).re) (y:=fun r => (X.y r).re)
    (h:=fun r => (X.h r).re) (j:=fun r => (X.j r).re)
    (real_deriv (s.df x)) (real_deriv (s.dy x)) (real_deriv (s.dh x)) (real_deriv (s.dj x))
  have b := C.flux_deriv t (f:=fun r => (X.f r).im) (y:=fun r => (X.y r).im)
    (h:=fun r => (X.h r).im) (j:=fun r => (X.j r).im)
    (imag_deriv (s.df x)) (imag_deriv (s.dy x)) (imag_deriv (s.dh x)) (imag_deriv (s.dj x))
  apply (a.add b).congr_deriv
  obtain ⟨e,u⟩ := C.components X x
  simp only [value, surplus, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply, e, u]
  ring

theorem continuous_value (t : Test) (s : X.Smooth) : Continuous (C.value t X) := by
  have a := Complex.continuous_re.comp (s.cf.star.mul (C.op_cont s))
  exact a.sub (continuous_const.mul (Complex.continuous_normSq.comp s.cf))

theorem continuous_surplus (t : Test) (s : X.Smooth) : Continuous (C.surplus t X) := by
  have cz : Continuous C.z := continuous_iff_continuousAt.mpr fun x => (C.z_rate x).continuousAt
  have cv : Continuous C.v := continuous_iff_continuousAt.mpr fun x => (C.v_rate x).continuousAt
  have cf := s.cf
  have cy := s.cy
  have ch := s.ch
  unfold surplus
  cases t <;>
    simp only [Test.quadratic, Test.potential, Test.accel, Test.speedSq, Test.u,
      Test.a, Test.b, Test.c, Test.da, Test.db, Test.dc] <;>
    fun_prop

theorem estimate (t : Test) (s : X.Smooth) :
    (∫ x in (0:ℝ)..P, C.value t X x) ≤ C.total t X P - C.total t X 0 := by
  have v := (C.continuous_value t s).intervalIntegrable (μ:=volume) 0 P
  have k := (C.continuous_surplus t s).intervalIntegrable (μ:=volume) 0 P
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => C.total_deriv t s x) (v.add k)]
  refine intervalIntegral.integral_mono_on C.pos.le v (v.add k) ?_
  intro x hx
  have h := t.nonneg (C.range x hx) (C.square x)
  exact le_add_of_nonneg_right (add_nonneg (h _ _ _) (h _ _ _))

end Cell

end

section

def pair (P : ℝ) (f g : ℝ → ℂ) : ℂ := ∫ x in (0:ℝ)..P, conj (f x) * g x
def mass (P : ℝ) (f : ℝ → ℂ) : ℝ := ∫ x in (0:ℝ)..P, Complex.normSq (f x)

variable {P : ℝ} {f g l : ℝ → ℂ}

theorem pair_self (P : ℝ) (f : ℝ → ℂ) : pair P f f = ↑(mass P f) := by
  unfold mass pair
  simp_rw [← Complex.normSq_eq_conj_mul_self]
  exact Complex.ofRealLI.intervalIntegral_comp_comm _

theorem pair_conj (P : ℝ) (f g : ℝ → ℂ) : pair P g f = conj (pair P f g) := by
  unfold pair
  rw [← intervalIntegral.intervalIntegral_conj]
  simp_rw [map_mul,starRingEnd_self_apply,mul_comm (f _)]

theorem pair_right (P : ℝ) (cf : Continuous f) (cg : Continuous g) (cl : Continuous l)
    (a b : ℂ) :
    pair P f (fun x => a * g x + b * l x) = a * pair P f g + b * pair P f l := by
  have cg' : Continuous (fun x => conj (f x) * g x) := cf.star.mul cg
  have cl' : Continuous (fun x => conj (f x) * l x) := cf.star.mul cl
  have e (x : ℝ) : conj (f x) * (a * g x + b * l x) =
      a * (conj (f x) * g x) + b * (conj (f x) * l x) := by ring
  unfold pair
  simp_rw [e]
  have d : Continuous (fun x => a * (conj (f x) * g x)) := continuous_const.mul cg'
  have e' : Continuous (fun x => b * (conj (f x) * l x)) := continuous_const.mul cl'
  rw [intervalIntegral.integral_add (d.intervalIntegrable 0 P)
    (e'.intervalIntegrable 0 P),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem pair_congr (hP : 0 < P) (e : EqOn g l (Icc 0 P)) :
    pair P f g = pair P f l := by
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le hP.le]
  exact fun x hx => congrArg (conj (f x) * ·) (e hx)

theorem mass_pos (hP : 0 < P) (cf : Continuous f)
    (p : ∃ x ∈ Icc (0:ℝ) P, f x ≠ 0) : 0 < mass P f := by
  refine intervalIntegral.integral_pos hP (Complex.continuous_normSq.comp cf).continuousOn
    (fun x _ => Complex.normSq_nonneg _) ?_
  obtain ⟨x,hx,d⟩ := p
  exact ⟨x,hx,Complex.normSq_pos.mpr d⟩

theorem zero_deriv (hP : 0 < P) (d : ∀ x, HasDerivAt f (g x) x)
    (p : ∀ x ∈ Icc (0:ℝ) P, f x = 0) (x : ℝ) (hx : x ∈ Icc (0:ℝ) P) : g x = 0 := by
  have e : HasDerivWithinAt f 0 (Icc 0 P) x :=
    (hasDerivWithinAt_const x (Icc 0 P) (0:ℂ)).congr p (p x hx)
  have unique := uniqueDiffOn_Icc hP x hx
  exact ((d x).hasDerivWithinAt.derivWithin unique).symm.trans (e.derivWithin unique)

namespace Jet

variable {X : Jet}

theorem Smooth.zero (s : X.Smooth) (hP : 0 < P) (m : ¬X.Nonzero P) :
    ∀ x ∈ Icc (0:ℝ) P, X.f x = 0 ∧ X.y x = 0 ∧ X.h x = 0 ∧ X.j x = 0 ∧ X.l x = 0 := by
  have a : ∀ x ∈ Icc (0:ℝ) P, X.f x = 0 := fun x hx => by
    by_contra h; exact m ⟨x,hx,h⟩
  have b := zero_deriv hP s.df a
  have c := zero_deriv hP s.dy b
  have e := zero_deriv hP s.dh c
  have l := zero_deriv hP s.dj e
  exact fun x hx => ⟨a x hx,b x hx,c x hx,e x hx,l x hx⟩

theorem Smooth.positive (s : X.Smooth) (hP : 0 < P) (d : X.y 0 ≠ 0) :
    0 < mass P X.f := by
  apply mass_pos hP s.cf
  by_contra h
  exact d (s.zero hP h 0 (left_mem_Icc.mpr hP.le)).2.1

end Jet

end

section

namespace Cell

variable {P : ℝ} {ζ : ℂ} {X : Jet} (C : Cell P)

theorem phase_product (unit : ‖ζ‖ = 1) (a b : ℂ) :
    conj (ζ*a)*(ζ*b) = conj a * b := by
  have e : conj ζ * ζ = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, unit]
    norm_num
  rw [map_mul,show conj ζ * conj a * (ζ*b) = (conj ζ*ζ)*(conj a*b) by ring,e,one_mul]

theorem total_end (t : Test) (x : ℝ) (hx : C.z x = 0) (w : C.W x = 0)
    (p : t = .all ∨ X.y x = 0) :
    C.total t X x = -4*(conj (X.f x)*X.j x).re + 4*(conj (X.y x)*X.h x).re +
      (2*t.b 0 - 45)*(conj (X.f x)*X.y x).re := by
  have d : t.c 0 = 0 ∨ X.y x = 0 := Or.imp (by rintro rfl; norm_num [Test.c]) id p
  simp only [total,flux,raw,Test.correction,C.coord,Test.u,hx,w,t.a_zero,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  rcases d with k|k
  · rw [k];ring
  · rw [k,Complex.zero_re,Complex.zero_im]; ring

theorem end_jump (t : Test) (unit : ‖ζ‖ = 1) (m : X.Matches P ζ)
    (p : t = .all ∨ X.y 0 = 0) :
    C.total t X P - C.total t X 0 = 4*(conj (X.y 0) * X.jump P ζ).re := by
  have d : t = .all ∨ X.y P = 0 := p.imp_right (by intro h;rw [m.m1,h,mul_zero])
  rw [C.total_end t P C.finish C.right d, C.total_end t 0 C.start C.left p,m.m0,m.m1,m.m3,
    phase_product unit,phase_product unit]
  have e : conj (ζ * X.y 0) * X.h P =
      conj (X.y 0) * X.jump P ζ + conj (X.y 0) * X.h 0 := by
    rw [map_mul,Jet.jump];ring
  rw [e,Complex.add_re]
  ring

theorem value_integral (t : Test) (s : X.Smooth) :
    (∫ x in (0:ℝ)..P, C.value t X x) =
      (pair P X.f (C.op X)).re - t.bound * mass P X.f := by
  have a : Continuous (fun x => conj (X.f x) * C.op X x) := s.cf.star.mul (C.op_cont s)
  have b : Continuous (fun x => (conj (X.f x) * C.op X x).re) :=
    Complex.continuous_re.comp a
  have c : Continuous (fun x => t.bound * Complex.normSq (X.f x)) :=
    continuous_const.mul (Complex.continuous_normSq.comp s.cf)
  unfold value pair mass
  rw [intervalIntegral.integral_sub (b.intervalIntegrable 0 P) (c.intervalIntegrable 0 P),
    intervalIntegral.integral_const_mul]
  exact congrArg (fun x => x - t.bound * ∫ y in (0:ℝ)..P, Complex.normSq (X.f y))
    (Complex.reCLM.intervalIntegral_comp_comm (a.intervalIntegrable (μ:=volume) 0 P))

theorem growth (unit : ‖ζ‖ = 1) (m : X.Matches P ζ) (s : X.Smooth) :
    (pair P X.f (C.op X)).re ≤ 3 * mass P X.f + 4*(conj (X.y 0)*X.jump P ζ).re := by
  have k := C.estimate Test.all s
  rw [C.value_integral _ s, C.end_jump _ unit m (Or.inl rfl),Test.bound] at k
  linarith

theorem pinned (unit : ‖ζ‖ = 1) (m : X.Matches P ζ) (s : X.Smooth) (h : X.y 0 = 0) :
    (pair P X.f (C.op X)).re ≤ -(7/2) * mass P X.f := by
  have k := C.estimate Test.pinned s
  rw [C.value_integral _ s, C.end_jump _ unit m (Or.inr h), Test.bound,h,map_zero,
      zero_mul,Complex.zero_re] at k
  linarith

end Cell

end

end LemniscateSpectrum
