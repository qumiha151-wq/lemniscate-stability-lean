import SolitonClassification.Excess.PitchQuantization
import SolitonClassification.Limits.PositiveClock
import SolitonClassification.Limits.ArcCorrector

/-! # A globally regularized change to the square-root stress clock -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

namespace Peak

def base (p : Profile) := conj (p.slow.W 0)
theorem base_norm (p : Profile) : ‖base p‖=1 := by rw [base,RCLike.norm_conj];exact p.slow_peak
theorem base_unit (p : Profile) : base p*conj (base p)=1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,base_norm];simp

def orient (p : Profile) (e : ℝ) (i : e^2=1) : Motion where
  h := p.slow.h
  hp := p.slow.hp
  D := p.D
  Y t := (e:ℂ)*p.slow.Y (e*t)*base p
  T t := p.slow.T (e*t)*base p
  K t := e*p.slow.K (e*t)
  J t := p.slow.J (e*t)
  F t := e*p.slow.F (e*t)
  unit t := by rw [norm_mul,p.slow.unit,base_norm,one_mul]
  dY t := by
    have k : (e:ℂ)^2=1 := by exact_mod_cast i
    apply ((((p.slow.dY _).scomp t (hasDerivAt_const_mul e)).const_mul
      (e:ℂ)).mul_const (base p)).congr_deriv
    rw [Complex.real_smul,←mul_assoc,←sq,k,one_mul]
  dT t := by
    apply (((p.slow.dT _).scomp t (hasDerivAt_const_mul e)).mul_const (base p)).congr_deriv
    rw [Complex.real_smul,Complex.ofReal_mul]
    ring
  dK t := by
    apply (((p.slow.dK _).comp t (hasDerivAt_const_mul e)).const_mul e).congr_deriv
    linear_combination p.slow.h*p.slow.J (e*t)*i
  dJ t := by
    apply ((p.slow.dJ _).comp t (hasDerivAt_const_mul e)).congr_deriv
    rw [mul_pow,pow_succ e,i]
    ring
  project t := by
    change _=(_*conj (p.slow.D*_)-p.slow.D*_)/2
    have v : base p^2*conj (base p)=base p := by
      rw [sq,mul_assoc,base_unit,mul_one]
    have k := p.slow.project (e*t)
    simp only [Complex.ofReal_mul,map_mul,Complex.conj_ofReal] at k ⊢
    linear_combination e*base p*k -
      (e:ℂ)*p.slow.T (e*t)^2*conj p.slow.D*conj (p.slow.Y (e*t))/2*v

theorem stress (p : Profile) (i : e^2=1) (t : ℝ) :
    (orient p e i).W t=p.slow.W (e*t)*base p := by
  change (↑(e*p.slow.K (e*t):ℝ)^2/2+↑(p.slow.J (e*t))*Complex.I)*
    (p.slow.T (e*t)*base p)=_
  rw [←Complex.ofReal_pow,mul_pow,i,one_mul,Complex.ofReal_pow,Motion.W,mul_assoc]

theorem size (p : Profile) (i : e^2=1) (t : ℝ) :
    (orient p e i).w t=p.slow.w (e*t) := by
  rw [Motion.w,stress,norm_mul,base_norm,mul_one]; rfl

theorem maximum (p : Profile) (i : e^2=1) : (orient p e i).W 0=1 := by
  rw [stress,mul_zero,base,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    show ‖p.slow.W 0‖=1 from p.slow_peak,one_pow,Complex.ofReal_one]

theorem origin (p : Profile) (i : e^2=1) :
    (orient p e i).Y 0/(D:ℂ)=(e:ℂ)*initial p := by
  change (e:ℂ)*p.slow.Y (e*0)*base p/D=_
  rw [mul_zero,base,initial]; ring

theorem position (p : Profile) (i : e^2=1) (t : ℝ) :
    ‖(orient p e i).Y t‖≤Profile.radiusBound := by
  change ‖(e:ℂ)*p.slow.Y (e*t)*base p‖≤_
  have h : |e|=1 := by rcases cases_sign i with rfl|rfl <;> norm_num
  rw [norm_mul,base_norm,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,h,one_mul]
  exact p.position_bound _

end Peak

end

/-! ## Globally invertible regularization of the square root of stress -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

/-- The time change uses a positive floor κ. On each live interval
its derivative is exactly the square root of the stress divided by ω. -/
structure Dial where
  z : Motion
  κ : ℝ
  pos : 0<κ
  cap : κ≤1
  start : z.W 0=1
  bounded : ∀ t, z.w t≤1
  time : ℝ ≃o ℝ
  zero : time 0=0
  rate : ∀ t, HasDerivAt time (max κ (radius z.W (time t))/omega0) t

theorem dial_exists (z : Motion) (j : ∀ t, z.w t≤1)
    (a : 0<κ) (b : κ≤1) :
    ∃ f : ℝ ≃o ℝ, f 0=0 ∧ ∀ t, HasDerivAt f (max κ (radius z.W (f t))/omega0) t := by
  let u := fun t => omega0/max κ (radius z.W t)
  have w (t : ℝ) : κ≤max κ (radius z.W t) := le_max_left _ _
  have l (t : ℝ) : omega0 ≤ u t := by
    have v : radius z.W t≤1 := by
      rw [radius,Real.sqrt_le_one]
      exact j t
    exact le_div_self omega0_pos.le (a.trans_le (w t)) (max_le b v)
  have c : Continuous u :=
    continuous_const.div (continuous_const.max z.W_c.norm.sqrt)
      (fun t => (a.trans_le (w t)).ne')
  obtain ⟨g,h⟩ := real_clock (cumulative_d c) omega0_pos l
  have q : (⇑g)=cumulative u := funext h
  refine ⟨g.symm,?_,fun t => ?_⟩
  · rw [OrderIso.symm_apply_eq,h];simp [cumulative]
  · have k : HasDerivAt g (u (g.symm t)) (g.symm t) := by rw [q];exact cumulative_d c _
    have e := HasDerivAt.of_local_left_inverse g.symm.continuous.continuousAt k
      (omega0_pos.trans_le (l _)).ne' (Eventually.of_forall g.apply_symm_apply)
    simpa only [u,inv_div] using e

def dial (p : Profile) (i : e^2=1) (a : 0<κ) (b : κ≤1) : Dial :=
  let z := Peak.orient p e i
  let k : ∀ t, z.w t≤1 := fun t => (Peak.size p i t).trans_le (p.slow_unit _)
  let h := dial_exists z k a b
  ⟨z,κ,a,b,Peak.maximum p i,k,h.choose,h.choose_spec.1,h.choose_spec.2⟩

end

/-! ## Normalized displacement, momentum and stress direction in the slow clock -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

namespace Dial
variable (q : Dial)

def U (x : ℝ) : ℂ := q.z.Y (q.time x)/(D:ℂ)
def V (x : ℝ) := momentum q.z.W (q.time x)
def E (x : ℝ) := q.z.e (q.time x)
def r (x : ℝ) := radius q.z.W (q.time x)
def force (x : ℝ) := q.z.D*q.U x

@[simp] theorem time_zero : q.time 0=0 := q.zero
@[simp] theorem r_start : q.r 0=1 := by simp [r,radius,q.start]
@[simp] theorem V_start : q.V 0=1 := by simp [V,momentum,radius,q.start]

theorem U_c : Continuous q.U := (q.z.Y_c.comp q.time.continuous).div_const _
theorem r_c : Continuous q.r := (q.z.W_c.comp q.time.continuous).norm.sqrt
theorem r_le (x : ℝ) : q.r x≤1 := by rw [r,radius,Real.sqrt_le_one];exact q.bounded _
theorem r_nn (x : ℝ) : 0≤q.r x := Real.sqrt_nonneg _
theorem r_sq (x : ℝ) : q.r x^2=q.z.w (q.time x) := radius_sq q.z.W _
theorem V_norm (x : ℝ) : ‖q.V x‖=q.r x := momentum_norm q.z.W _

theorem V_c : Continuous q.V := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact momentum_limit ((q.z.W_c.comp q.time.continuous).tendsto x)

theorem V_factor (x : ℝ) : q.V x=(q.r x:ℂ)*q.E x := by
  by_cases h : q.r x=0
  · rw [h,Complex.ofReal_zero,zero_mul]
    exact norm_eq_zero.mp ((q.V_norm x).trans h)
  change q.z.W (q.time x)/(q.r x:ℂ)=
    (q.r x:ℂ)*(q.z.W (q.time x)/(q.z.w (q.time x):ℂ))
  rw [←q.r_sq,Complex.ofReal_pow]
  field_simp [Complex.ofReal_ne_zero.mpr h]

theorem wr (x : ℝ) : q.z.r (q.time x)=√2*q.r x :=
  Real.sqrt_mul (by norm_num) _

theorem load (x : ℝ) : q.z.D*q.z.Y (q.time x)=(D:ℂ)*q.force x := by
  unfold force U
  field_simp [Complex.ofReal_ne_zero.mpr D_pos.ne']

theorem gamma_d : omega0*D=γ := by unfold D; linarith only [freq]

variable {q}

theorem r_pos (h : q.κ≤q.r x) : 0<q.r x := q.pos.trans_le h
theorem live (h : q.κ≤q.r x) : 0<q.z.w (q.time x) := by
  rw [←q.r_sq]
  exact sq_pos_of_pos (r_pos h)

theorem E_norm (h : q.κ≤q.r x) : ‖q.E x‖=1 := q.z.e_unit (live h)
theorem dtime (h : q.κ≤q.r x) : HasDerivAt q.time (q.r x/omega0) x := by
  exact (q.rate x).congr_deriv (congrArg (· / omega0) (max_eq_right h))

theorem U_d (h : q.κ≤q.r x) :
    HasDerivAt q.U ((q.r x:ℂ)/γ * q.z.T (q.time x)) x := by
  apply (((q.z.dY _).scomp x (dtime h)).div_const (D:ℂ)).congr_deriv
  rw [Complex.real_smul,Complex.ofReal_div,←gamma_d,Complex.ofReal_mul]
  ring

theorem r_d (h : q.κ≤q.r x) :
    HasDerivAt q.r (q.z.v (q.time x)*q.z.F (q.time x)/(2*omega0)) x := by
  apply (((q.z.w_d (live h)).sqrt (live h).ne').comp x (dtime h)).congr_deriv
  change _/(2*q.r x)*(q.r x/omega0)=_
  have a := r_pos h
  field_simp
end Dial

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.Peak.stress
#print axioms ClosedSimilarity.Limits.Excess.Peak.maximum
#print axioms ClosedSimilarity.Limits.Excess.dial_exists
#print axioms ClosedSimilarity.Limits.Excess.Dial.U_d
#print axioms ClosedSimilarity.Limits.Excess.Dial.r_d
#print axioms ClosedSimilarity.Limits.Excess.Dial.V_factor
