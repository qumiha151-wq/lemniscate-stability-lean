import LemniscateSpectrum.Energy
import LemniscateSpectrum.Hill
import LemniscateSpectrum.Comparison
import LemniscateSpectrum.Evolution

/-! The symmetric square, three conservation laws and exact quadratic vanishing. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace LemniscateSpectrum
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

namespace Cell
variable {P : ℝ} (C : Cell P) (X : Jet)

/-- Reduction to the symmetric square equation. The quantity J is the
Wronskian with U' multiplied by a constant. -/
def G (x : ℝ) : ℂ := X.h x + 6 * (C.U x : ℂ) * X.f x
def R (x : ℝ) : ℂ := X.j x + 6 * (C.W x : ℂ)*X.f x + 6*(C.U x : ℂ)*X.y x
def J (x : ℝ) : ℂ := 21/8 * ((C.W x : ℂ)*X.y x - (1-3*(C.U x:ℂ)^2)*X.f x)
def V (x : ℝ) : ℂ := 21/16 * (C.U x : ℂ)
def T (x : ℝ) : ℂ := 21/16 * (C.W x : ℂ)

variable {X}

theorem U_cast (x : ℝ) :
    HasDerivAt (fun s => (C.U s:ℂ)) (C.W x:ℂ) x := (C.U_rate x).ofReal_comp

theorem W_cast (x : ℝ) :
    HasDerivAt (fun s => (C.W s:ℂ)) (1-3*(C.U x:ℂ)^2) x := by
  simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_pow] using (C.W_rate x).ofReal_comp

theorem V_deriv (x : ℝ) : HasDerivAt C.V (C.T x) x :=
  (C.U_cast x).const_mul _

theorem G_deriv (s : X.Smooth) (x : ℝ) : HasDerivAt (C.G X) (C.R X x) x := by
  apply ((s.dh x).add (((C.U_cast x).const_mul 6).mul (s.df x))).congr_deriv
  unfold R;ring

theorem R_deriv (s : X.Smooth) (x : ℝ) :
    HasDerivAt (C.R X) (C.J X x - 4*C.V x*C.G X x - C.op X x/4) x := by
  have a := ((C.W_cast x).const_mul 6).mul (s.df x)
  have b := ((C.U_cast x).const_mul 6).mul (s.dy x)
  apply (((s.dj x).add a).add b).congr_deriv
  unfold J V G op
  ring

theorem J_deriv (s : X.Smooth) (x : ℝ) :
    HasDerivAt (C.J X) (2*C.T x*C.G X x) x := by
  have a := (C.W_cast x).mul (s.dy x)
  have b := ((((C.U_cast x).pow 2).const_mul 3).const_sub 1).mul (s.df x)
  apply ((a.sub b).const_mul (21/8)).congr_deriv
  simp only [Pi.pow_apply,G,T]
  ring

end Cell

end

section

namespace Profile
variable {P : ℝ} (Q : Profile P) (X : Jet) (F H : Wave)

/-- The Lagrange concomitant of the skew third-order operator,
paired with a product of two Hill solutions. -/
def concomitant (x : ℝ) : ℂ :=
  Q.cell.J X x * F.f x * H.f x -
  Q.cell.R X x * ((F.y x : ℂ)*H.f x + (F.f x:ℂ)*H.y x) +
  Q.cell.G X x * (2*(F.y x:ℂ)*H.y x - 2*Q.cell.V x*F.f x*H.f x)

variable {Q X F H}

theorem Solves.cast_y (s : Q.Solves F) (x : ℝ) :
    HasDerivAt (fun r => (F.y r:ℂ)) (-Q.cell.V x * F.f x) x := by
  apply (s.dy x).ofReal_comp.congr_deriv
  simp only [Cell.V,cell,hill]
  push_cast
  ring

theorem concomitant_deriv (a : Q.Solves F) (b : Q.Solves H) (t : X.Smooth) (x : ℝ) :
    HasDerivAt (Q.concomitant X F H)
      (Q.cell.op X x/4 * ((F.y x:ℂ)*H.f x + (F.f x:ℂ)*H.y x)) x := by
  have u := (a.df x).ofReal_comp
  have v := (b.df x).ofReal_comp
  have p := a.cast_y x
  have q := b.cast_y x
  have A := ((Q.cell.J_deriv t x).mul u).mul v
  have B := (Q.cell.R_deriv t x).mul ((p.mul v).add (u.mul q))
  have D := ((p.const_mul 2).mul q).sub ((((Q.cell.V_deriv x).const_mul 2).mul u).mul v)
  apply ((A.sub B).add ((Q.cell.G_deriv t x).mul D)).congr_deriv
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
  ring

theorem conserved (a : Q.Solves F) (b : Q.Solves H) (t : X.Smooth)
    (zero : Q.cell.Equation X 0) :
    Q.concomitant X F H P = Q.concomitant X F H 0 := by
  have d (x : ℝ) (hx : x ∈ uIcc (0:ℝ) P) :
      HasDerivAt (Q.concomitant X F H) 0 x := by
    rw [uIcc_of_le Q.pos.le] at hx
    simpa only [zero x hx,zero_mul,zero_div] using concomitant_deriv a b t x
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt d (intervalIntegrable_const (c:=(0:ℂ)))
  rw [intervalIntegral.integral_zero] at k
  exact sub_eq_zero.mp k.symm

end Profile

end

section

namespace Cell
variable {P : ℝ} (C : Cell P)

/-- Rotation, normalized by unit slope at the first crest. -/
def rotation : Jet where
  f x := -(C.W x:ℂ)/2
  y x := -(1-3*(C.U x:ℂ)^2)/2
  h x := 3*(C.U x:ℂ)*C.W x
  j x := 3*((C.W x:ℂ)^2 + (C.U x:ℂ)*(1-3*(C.U x:ℂ)^2))
  l x := (9-45*(C.U x:ℂ)^2)*C.W x

theorem rotation_smooth : C.rotation.Smooth := by
  have du := C.U_cast
  have dw := C.W_cast
  constructor
  · exact fun x => (dw x).neg.div_const 2
  · intro x
    apply (((((du x).pow 2).const_mul 3).const_sub 1).neg.div_const 2).congr_deriv
    simp only [rotation]
    ring
  · intro x
    apply (((du x).const_mul 3).mul (dw x)).congr_deriv
    simp only [rotation]
    ring
  · intro x
    have h := ((du x).pow 2).const_mul 3
    apply ((((dw x).pow 2).add ((du x).mul (h.const_sub 1))).const_mul 3).congr_deriv
    simp only [rotation,Pi.pow_apply]
    ring
  · have a := continuous_iff_continuousAt.mpr fun x => (C.U_rate x).continuousAt
    have b := continuous_iff_continuousAt.mpr fun x => (C.W_rate x).continuousAt
    simp only [rotation]
    fun_prop

theorem rotation_steady : C.Equation C.rotation 0 := by
  intro x _
  simp only [rotation,op]
  ring

theorem startU : C.U 0 = 1 := by simp [C.coord,C.start,Test.u]

theorem endU : C.U P = 1 := by simp [C.coord,C.finish,Test.u]

theorem rotation_data {x : ℝ} (hu : C.U x = 1) (hw : C.W x = 0) :
    C.rotation.f x = 0 ∧ C.rotation.y x = 1 ∧ C.rotation.h x = 0 ∧ C.rotation.j x = -6 := by
  norm_num [rotation,hu,hw]

theorem neutral : C.Shot 1 0 C.rotation ∧ C.rotation.jump P 1 = 0 := by
  obtain ⟨a,b,c,d⟩ := C.rotation_data C.startU C.left
  obtain ⟨e,f,g,h⟩ := C.rotation_data C.endU C.right
  exact ⟨⟨⟨C.rotation_smooth,⟨by rw [e,a,one_mul],by rw [f,b,one_mul],by rw [h,d,one_mul]⟩,
    C.rotation_steady⟩,b⟩,by simp only [Jet.jump,g,c,mul_zero,sub_self]⟩

end Cell

end

section

namespace Cell
variable {P : ℝ} (C : Cell P)

/-- Forced matching data independent of the phase, even at ζ = 1. -/
structure Kick (ζ : ℂ) (Y : Jet) : Prop where
  smooth : Y.Smooth
  steady : C.Equation Y 0
  slope : Y.y 0 = 0
  value : Y.f P = ζ * Y.f 0
  tilt : Y.y P = 1
  bend : Y.j P = ζ * Y.j 0 - 6

end Cell

namespace Jet

def weight (a b : ℝ) : ℂ := 2*(a:ℂ)*b-21/8

def crest (Y : Jet) (a b : ℝ) (x : ℝ) : ℂ :=
  21/4*Y.f x - ((a:ℂ)+b)*(Y.j x+6*Y.y x) + weight a b*(Y.h x+6*Y.f x)

def defect (P : ℝ) (ζ : ℂ) (Y : Jet) : ℂ := Y.h P - ζ * Y.h 0

theorem weight_ne (m : ℝ) : weight m (-m) ≠ 0 := by
  have h : 2*m*(-m)-21/8 ≠ 0 := by nlinarith [sq_nonneg m]
  have t := Complex.ofReal_ne_zero.mpr h
  push_cast at t
  simpa only [weight,Complex.ofReal_neg] using t
end Jet

namespace Profile
variable {P : ℝ} {Q : Profile P} {F H : Wave} {Y : Jet} {ζ : ℂ}

theorem at_peak {x a b r s : ℝ} (u : Q.cell.U x = 1) (w : Q.cell.W x = 0)
    (e : F.f x = r) (h : F.y x = r*a) (l : H.f x = s) (k : H.y x = s*b) :
    Q.concomitant Y F H x = ↑(r*s) * Y.crest a b x := by
  simp only [concomitant,Cell.J,Cell.G,Cell.R,Cell.V,u,w,e,h,l,k,Jet.crest,Jet.weight]
  push_cast
  ring

theorem transfer (p : Q.cell.Kick ζ Y)
    {a b r s : ℝ} (f : Q.Solves F) (g : Q.Solves H)
    (f₀ : F.f 0 = 1) (u₀ : F.y 0 = a) (g₀ : H.f 0 = 1) (v₀ : H.y 0 = b)
    (f₁ : F.f P = r) (u₁ : F.y P = r*a) (g₁ : H.f P = s) (v₁ : H.y P = s*b) :
    (1-↑(r*s)*ζ)*Y.crest a b 0 = ↑(r*s)*Jet.weight a b * Y.defect P ζ := by
  have c := conserved f g p.smooth p.steady
  rw [at_peak Q.cell.endU Q.cell.right f₁ u₁ g₁ v₁,
      at_peak Q.cell.startU Q.cell.left f₀ (by rw [one_mul,u₀]) g₀ (by rw [one_mul,v₀]),
      one_mul,Complex.ofReal_one,one_mul] at c
  simp only [Jet.crest,p.slope,p.value,p.tilt,p.bend] at c
  simp only [Jet.crest,p.slope,Jet.defect]
  linear_combination -c

end Profile

end

section

namespace Jet

/-- Three conserved quantities and the prescribed derivative determine the four initial data. -/
theorem recover {Y : Jet} {m : ℝ} (hm : m ≠ 0) (y : Y.y 0 = 0)
    (a : Y.crest m m 0 = 0) (b : Y.crest m (-m) 0 = 0) (c : Y.crest (-m) (-m) 0 = 0) :
    Y.data 0 = 0 := by
  have u : (m:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  simp only [crest,weight,y,Complex.ofReal_neg] at a b c
  have j : Y.j 0 = 0 := by
    apply (mul_eq_zero.mp (show (m:ℂ)*Y.j 0 = 0 by linear_combination (c-a)/4)).resolve_left u
  have g : Y.h 0 + 6*Y.f 0 = 0 := by
    apply (mul_eq_zero.mp (show (m:ℂ)^2*(Y.h 0 + 6*Y.f 0) = 0 by
      linear_combination (a+c-2*b)/8)).resolve_left (pow_ne_zero _ u)
  rw [g] at b
  have f : Y.f 0 = 0 := by linear_combination (4/21:ℂ)*b
  have h : Y.h 0 = 0 := by simpa [f] using g
  simp only [data,f,y,h,j]; rfl

end Jet

namespace Profile.Paired
variable {P : ℝ} {Q : Profile P} (B : Paired Q) {ζ : ℂ} {Y : Jet}

def coefficient (Y : Jet) : ℂ := Y.crest B.m (-B.m) 0 / Jet.weight B.m (-B.m)

theorem middle (k : Q.cell.Kick ζ Y) :
    Y.defect P ζ = (1-ζ)*B.coefficient Y := by
  have h := transfer k B.f B.g B.f₀ B.df₀ B.g₀ B.dg₀ B.f₁ B.df₁ B.g₁ B.dg₁
  rw [B.inv,Complex.ofReal_one,one_mul,one_mul] at h
  rw [coefficient,←mul_div_assoc,h,mul_div_cancel_left₀ _ (Jet.weight_ne _)]

theorem scaled_ne {r : ℝ} (incompatible : r^2 ≠ 1) (unit : ‖ζ‖ = 1) :
    1 - ↑(r*r)*ζ ≠ (0:ℂ) := by
  intro h
  have a := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one,norm_mul,unit,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_self_nonneg r)] at a
  exact incompatible ((sq _).trans a.symm)

theorem nonvanishing (k : Q.cell.Kick ζ Y) (unit : ‖ζ‖ = 1) : B.coefficient Y ≠ 0 := by
  intro h
  have i := B.middle k
  rw [h,mul_zero] at i
  have a := transfer k B.f B.f B.f₀ B.df₀ B.f₀ B.df₀ B.f₁ B.df₁ B.f₁ B.df₁
  have c := transfer k B.g B.g B.g₀ B.dg₀ B.g₀ B.dg₀ B.g₁ B.dg₁ B.g₁ B.dg₁
  rw [i,mul_zero] at a c
  have b := (div_eq_zero_iff.mp h).resolve_right (Jet.weight_ne _)
  have w := Jet.recover B.nonzero k.slope
    ((mul_eq_zero.mp a).resolve_left (scaled_ne B.large.ne' unit)) b
    ((mul_eq_zero.mp c).resolve_left (scaled_ne B.small.ne unit))
  have v := k.steady.initial_zero k.smooth w P (right_mem_Icc.mpr Q.pos.le)
  have t : Y.y P = 0 := congrArg (fun x : Data => x.2.1) v
  exact one_ne_zero (k.tilt.symm.trans t)
end Profile.Paired

end

section

namespace Cell
variable {P : ℝ} (C : Cell P) (ζ : ℂ) (Y : Jet)

def combine : Jet := C.rotation.lin Y 1 (ζ-1)

variable {C ζ Y}

theorem Kick.shoot (k : C.Kick ζ Y) : C.Shot ζ 0 (C.combine ζ Y) := by
  obtain ⟨a,b,_,d⟩ := C.rotation_data C.startU C.left
  obtain ⟨e,f,_,h⟩ := C.rotation_data C.endU C.right
  refine ⟨⟨C.rotation_smooth.lin k.smooth _ _,⟨?_,?_,?_⟩,?_⟩,?_⟩
  · simp only [combine,Jet.lin,a,e,k.value];ring
  · simp only [combine,Jet.lin,b,f,k.slope,k.tilt];ring
  · simp only [combine,Jet.lin,d,h,k.bend];ring
  · intro x hx; rw [combine,op_lin,C.rotation_steady x hx,k.steady x hx];ring
  · simp [combine,Jet.lin,b,k.slope]

end Cell

namespace Profile.Paired
variable {P : ℝ} {Q : Profile P} (B : Paired Q) {ζ : ℂ} {Y : Jet}

theorem quadratic (k : Q.cell.Kick ζ Y) (unit : ‖ζ‖ = 1) :
    (Q.cell.combine ζ Y).jump P ζ = (‖ζ-1‖^2 : ℝ) * B.coefficient Y := by
  have a := (Q.cell.rotation_data Q.cell.startU Q.cell.left).2.2.1
  have b := (Q.cell.rotation_data Q.cell.endU Q.cell.right).2.2.1
  have e : Y.jump P ζ = conj ζ * Y.defect P ζ := by
    rw [Jet.jump,Jet.defect,mul_sub,←mul_assoc (conj ζ) ζ,(Jet.unit_prod unit).1,one_mul]
  rw [Cell.combine,Jet.jump_lin,e,B.middle k,← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self,map_sub,map_one]
  simp only [Jet.jump,a,b]
  linear_combination -(B.coefficient Y * (ζ-1)) * (Jet.unit_prod unit).1

end Profile.Paired

end

end LemniscateSpectrum
