import SolitonClassification.Remainders.TransverseStress

/-! # A free interval of the slow clock on a rotating support -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Remainders

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}

structure Face where
  z : Motion
  κ : ℝ
  pos : 0<κ
  cap : κ≤1
  bounded : ∀ t, z.w t≤1
  time : ℝ ≃o ℝ
  rate : ∀ t, HasDerivAt time (max κ (radius z.W (time t))/omega0) t

namespace Face
variable (q : Face)

def U (x : ℝ) : ℂ := q.z.Y (q.time x)/(D:ℂ)
def V (x : ℝ) := momentum q.z.W (q.time x)
def E (x : ℝ) := q.z.e (q.time x)
def r (x : ℝ) := radius q.z.W (q.time x)
def force (x : ℝ) := q.z.D*q.U x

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
end Face

end

/-! ## Phase lifting on a free positive interval -/

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}

def pulse (d : Face) := (√2*omega0)/d.z.h
theorem pulse_pos (d : Face) : 0<pulse d :=
  div_pos (mul_pos (by positivity) omega0_pos) d.z.hp

structure Lifted (d : Face) (L X : ℝ) (φ : ℝ → ℝ) : Prop where
  active : ∀ t ∈ Icc L X, d.κ≤d.r t
  clock : ∀ t ∈ Icc L X,
    HasDerivAt φ (d.z.clock (d.time t)*(d.r t/omega0)) t
  frame : ∀ t ∈ Icc L X, d.z.T (d.time t)=d.E t*wave (φ t)

theorem face_lift (h : L<X) (j : ∀ t ∈ Icc L X, d.κ≤d.r t) :
    ∃ φ, Lifted d L X φ := by
  have a : d.time L<d.time X := d.time.strictMono h
  have b (r : ℝ) (i : r ∈ Icc (d.time L) (d.time X)) : 0<d.z.w r := by
    let t := d.time.symm r
    have z : d.time t=r := d.time.apply_symm_apply r
    have k : t ∈ Icc L X := by
      constructor
      · rw [←d.time.le_iff_le,z]
        exact i.1
      rw [←d.time.le_iff_le,z]
      exact i.2
    rw [←z]
    exact Face.live (j t k)
  obtain ⟨g,l⟩ := d.z.lift a b
  have f (t : ℝ) (i : t∈Icc L X) : d.time t ∈ Icc (d.time L) (d.time X) :=
    ⟨d.time.monotone i.1,d.time.monotone i.2⟩
  refine ⟨g ∘ d.time,j,fun t i => (l _ (f t i)).1.comp t (Face.dtime (j _ i)),?_⟩
  intro t i
  exact d.z.tangent_phase (Face.live (j _ i)) (l _ (f t i)).2.1 (l _ (f t i)).2.2

namespace Lifted
variable (l : Lifted d L X φ)
include l

theorem U_d (i : x∈Icc L X) :
    HasDerivAt d.U (d.V x + d.V x/γ*(wave (φ x)-γ)) x := by
  have a := Complex.ofReal_ne_zero.mpr γ_pos.ne'
  apply (Face.U_d (l.active _ i)).congr_deriv
  rw [l.frame _ i,d.V_factor]
  field_simp
  ring

theorem V_d (i : x∈Icc L X) :
    HasDerivAt d.V (-d.force x + rhs (d.E x) (d.force x) (overtone (φ x))) x := by
  have b := l.active _ i
  apply ((momentum_d (d.z.W_d' _) (Face.live b)).scomp x (Face.dtime b)).congr_deriv
  apply Eq.trans _ (translate_frame (w:=wave (φ x)) (Face.E_norm b))
  rw [Complex.real_smul,Complex.ofReal_div,l.frame _ i,d.load,map_mul,Complex.conj_ofReal]
  change (d.r x:ℂ)/omega0*((3*((_ - (D:ℂ)*d.force x)/2) -
    d.E x^2*conj ((_ - (D:ℂ)*d.force x)/2))/(4*(d.r x:ℂ))) = _
  simp only [map_div₀,map_ofNat,map_sub,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  have a := Complex.ofReal_ne_zero.mpr (Face.r_pos b).ne'
  have o := Complex.ofReal_ne_zero.mpr omega0_pos.ne'
  field_simp
  ring

theorem phase_error (i : x∈Icc L X) :
    |d.z.clock (d.time x)*(d.r x/omega0)-d.r x^2/pulse d|≤
      ‖d.force x‖*3/(2*d.r x) := by
  have b := l.active _ i
  have k := Face.r_pos b
  have r := omega0_pos
  have v := d.z.clock_error (Face.live b)
  rw [d.wr,←d.r_sq,←norm_mul,d.load,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos D_pos] at v
  have m := mul_le_mul_of_nonneg_right v (show 0≤d.z.h*(d.r x/omega0) from
    mul_nonneg d.z.hp.le (by positivity))
  rw [← abs_of_nonneg (show 0≤d.z.h*(d.r x/omega0) from
    mul_nonneg d.z.hp.le (by positivity)),←abs_mul] at m
  have a := d.z.hp
  have j : √2*√2=2 := Real.mul_self_sqrt (by norm_num)
  refine le_trans (le_of_eq (congrArg abs ?_)) (m.trans_eq ?_)
  · unfold pulse
    field_simp
    linear_combination d.r x*d.z.h*j
  rw [abs_of_pos (by positivity : 0<d.z.h*(d.r x/omega0)),D]
  field_simp
end Lifted

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.Face.dtime
#print axioms ClosedSimilarity.Limits.Remainders.face_lift
#print axioms ClosedSimilarity.Limits.Remainders.Lifted.phase_error
