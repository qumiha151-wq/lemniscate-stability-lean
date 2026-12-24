import SolitonClassification.Excess.PeakClock
import SolitonClassification.Limits.StressPhase
import SolitonClassification.Limits.Correctors

/-! # Exact rates in the rotating frame of the slow oscillator -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

def beat (d : Dial) := (√2*omega0)/d.z.h
theorem beat_pos (d : Dial) : 0<beat d :=
  div_pos (mul_pos (by positivity) omega0_pos) d.z.hp

structure Lift (d : Dial) (X : ℝ) (φ : ℝ → ℝ) : Prop where
  active : ∀ t ∈ Icc 0 X, d.κ≤d.r t
  clock : ∀ t ∈ Icc 0 X,
    HasDerivAt φ (d.z.clock (d.time t)*(d.r t/omega0)) t
  frame : ∀ t ∈ Icc 0 X, d.z.T (d.time t)=d.E t*wave (φ t)

theorem lift (h : 0<X) (j : ∀ t ∈ Icc 0 X, d.κ≤d.r t) :
    ∃ φ, Lift d X φ := by
  have a : 0<d.time X := by simpa using d.time.strictMono h
  have b (r : ℝ) (i : r ∈ Icc 0 (d.time X)) : 0<d.z.w r := by
    let t := d.time.symm r
    have z : d.time t=r := d.time.apply_symm_apply r
    have k : t ∈ Icc 0 X := by
      constructor
      · rw [←d.time.le_iff_le,z,d.time_zero]
        exact i.1
      rw [←d.time.le_iff_le,z]
      exact i.2
    rw [←z]
    exact Dial.live (j t k)
  obtain ⟨g,l⟩ := d.z.lift a b
  have f (t : ℝ) (i : t∈Icc 0 X) : d.time t ∈ Icc 0 (d.time X) :=
    ⟨d.time_zero.ge.trans (d.time.monotone i.1),d.time.monotone i.2⟩
  refine ⟨g ∘ d.time,j,fun t i => (l _ (f t i)).1.comp t (Dial.dtime (j _ i)),?_⟩
  intro t i
  exact d.z.tangent_phase (Dial.live (j _ i)) (l _ (f t i)).2.1 (l _ (f t i)).2.2

theorem conj_d {g : ℝ → ℂ} {w : ℂ} (h : HasDerivAt g w x) :
    HasDerivAt (fun t => conj (g t)) (conj w) x :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h

theorem unit_conj {u : ℂ} (h : ‖u‖=1) : u*conj u=1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  simp

def rhs (u v g : ℂ) := (3:ℂ)/8*(3*u^2*g*conj v-conj g*v)
def overtone (θ : ℝ) := wave θ^2+1/3

theorem translate_frame {u v w : ℂ} (i : ‖u‖=1) :
    (3*(D:ℂ)/8/omega0)*((u*w)^2*conj v-v) -
      ((D:ℂ)/8/omega0)*u^2*conj ((u*w)^2*conj v-v) =
    -v+rhs u v (w^2+1/3) := by
  have k := unit_conj i
  have a : u^2*conj u^2=1 := by rw [←mul_pow,k,one_pow]
  have l : (D:ℂ)=3*(omega0:ℂ) := by rw [D];push_cast;rfl
  have c := Complex.ofReal_ne_zero.mpr omega0_pos.ne'
  rw [l,rhs,map_sub,map_mul,map_pow,map_mul,starRingEnd_self_apply,map_add,map_pow,
    map_div₀,map_one,map_ofNat]
  rw [show 3*(3*(omega0:ℂ))/8/omega0=9/8 by field_simp;ring,
    show 3*(omega0:ℂ)/8/omega0=3/8 by field_simp]
  linear_combination -(3:ℂ)/8*v*conj w^2*a

end

/-! ## Exact rotating-oscillator equations with zero-mean terms -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {φ : ℝ → ℝ}

namespace Lift
variable (l : Lift d X φ)
include l

theorem U_d (i : x∈Icc 0 X) :
    HasDerivAt d.U (d.V x + d.V x/γ*(wave (φ x)-γ)) x := by
  have a := Complex.ofReal_ne_zero.mpr γ_pos.ne'
  apply (Dial.U_d (l.active _ i)).congr_deriv
  rw [l.frame _ i,d.V_factor]
  field_simp
  ring

theorem V_d (i : x∈Icc 0 X) :
    HasDerivAt d.V (-d.force x + rhs (d.E x) (d.force x) (overtone (φ x))) x := by
  have b := l.active _ i
  apply ((momentum_d (d.z.W_d' _) (Dial.live b)).scomp x (Dial.dtime b)).congr_deriv
  apply Eq.trans _ (translate_frame (w:=wave (φ x)) (Dial.E_norm b))
  rw [Complex.real_smul,Complex.ofReal_div,l.frame _ i,d.load,map_mul,Complex.conj_ofReal]
  change (d.r x:ℂ)/omega0*((3*((_ - (D:ℂ)*d.force x)/2) -
    d.E x^2*conj ((_ - (D:ℂ)*d.force x)/2))/(4*(d.r x:ℂ))) = _
  simp only [map_div₀,map_ofNat,map_sub,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  have a := Complex.ofReal_ne_zero.mpr (Dial.r_pos b).ne'
  have o := Complex.ofReal_ne_zero.mpr omega0_pos.ne'
  field_simp
  ring

theorem phase_error (i : x∈Icc 0 X) :
    |d.z.clock (d.time x)*(d.r x/omega0)-d.r x^2/beat d|≤
      ‖d.force x‖*3/(2*d.r x) := by
  have b := l.active _ i
  have k := Dial.r_pos b
  have r := omega0_pos
  have v := d.z.clock_error (Dial.live b)
  rw [d.wr,←d.r_sq,←norm_mul,d.load,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos D_pos] at v
  have m := mul_le_mul_of_nonneg_right v (show 0≤d.z.h*(d.r x/omega0) from
    mul_nonneg d.z.hp.le (by positivity))
  rw [← abs_of_nonneg (show 0≤d.z.h*(d.r x/omega0) from
    mul_nonneg d.z.hp.le (by positivity)),←abs_mul] at m
  have a := d.z.hp
  have j : √2*√2=2 := Real.mul_self_sqrt (by norm_num)
  refine le_trans (le_of_eq (congrArg abs ?_)) (m.trans_eq ?_)
  · unfold beat
    field_simp
    linear_combination d.r x*d.z.h*j
  rw [abs_of_pos (by positivity : 0<d.z.h*(d.r x/omega0)),D]
  field_simp
end Lift

end

/-! ## Local derivatives of the coefficient fields in the oscillatory terms -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {φ : ℝ → ℝ}

namespace Dial
def dr (d : Dial) (x : ℝ) :=
  d.z.v (d.time x)*d.z.F (d.time x)/(2*omega0)
def slope (d : Dial) (x : ℝ) := d.z.clock (d.time x)*(d.r x/omega0)
def err (d : Dial) (x : ℝ) := d.r x*(d.slope x-d.r x^2/beat d)
end Dial

def freq2 (w : ℂ) := w^2+1/3
def moveV (u l w : ℂ) := -l+rhs u l (freq2 w)
def moveE (u l w v : ℂ) := moveV u l w - v*u
def moveL (u w r g : ℂ) := g*(r*u/γ*w)

def dRhs (u l q h k : ℂ) := (3:ℂ)/8*
  (3*(2*u*h)*q*conj l+3*u^2*q*conj k-conj q*k)

theorem dRhs_at {u l q : ℝ → ℂ} {du dl dq : ℂ}
    (a : HasDerivAt u du x) (b : HasDerivAt l dl x) (c : HasDerivAt q dq x) :
    HasDerivAt (fun t => rhs (u t) (l t) (q t))
      (dRhs (u x) (l x) (q x) du dl+rhs (u x) (l x) dq) x := by
  apply (((((((a.pow 2).const_mul 3).mul c).mul (conj_d b))).sub
    ((conj_d c).mul b)).const_mul ((3:ℂ)/8)).congr_deriv
  simp only [Pi.pow_apply,Pi.mul_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,dRhs,rhs]
  ring

namespace Lift
variable (l : Lift d X φ)
include l

theorem force_d (i : x∈Icc 0 X) :
    HasDerivAt d.force (moveL (d.E x) (wave (φ x)) (d.r x) d.z.D) x := by
  apply ((Dial.U_d (l.active _ i)).const_mul d.z.D).congr_deriv
  rw [l.frame _ i,moveL]
  ring

theorem direction_d (i : x∈Icc 0 X) :
    HasDerivAt d.E
      (moveE (d.E x) (d.force x) (wave (φ x)) (d.dr x)/d.r x) x := by
  have h := Dial.r_pos (l.active x i)
  have c := Complex.ofReal_ne_zero.mpr h.ne'
  have u : HasDerivAt d.r (d.dr x) x := Dial.r_d (l.active x i)
  have v : HasDerivAt d.V (moveV (d.E x) (d.force x) (wave (φ x))) x := l.V_d i
  refine HasDerivAt.congr_of_eventuallyEq (f:=d.V/(fun t => (d.r t:ℂ)))
    ((v.div u.ofReal_comp c).congr_deriv ?_) ?_
  · rw [moveE,d.V_factor]
    field_simp
  filter_upwards [d.r_c.continuousAt.eventually (lt_mem_nhds h)] with t j
  rw [Pi.div_apply,d.V_factor,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr j.ne')]
end Lift

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.lift
#print axioms ClosedSimilarity.Limits.Excess.translate_frame
#print axioms ClosedSimilarity.Limits.Excess.Lift.U_d
#print axioms ClosedSimilarity.Limits.Excess.Lift.V_d
#print axioms ClosedSimilarity.Limits.Excess.Lift.phase_error
#print axioms ClosedSimilarity.Limits.Excess.Lift.force_d
#print axioms ClosedSimilarity.Limits.Excess.Lift.direction_d
