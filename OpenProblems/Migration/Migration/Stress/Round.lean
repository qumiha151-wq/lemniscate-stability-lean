import Migration.Stress.Flow
import Migration.Stress.Conservation

/-! The expanding circle as an exact check of the geometric hypotheses and constants. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Stress
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

namespace Round

def R (t : ℝ) := Real.sqrt (Real.sqrt (1+2*max t 0))
theorem pos (t : ℝ) : 0 < R t := by
  have n := le_max_right t (0:ℝ)
  unfold R
  positivity

theorem cR : Continuous R :=
  (continuous_const.add ((continuous_id.max continuous_const).const_mul _)).sqrt.sqrt

theorem r4 {t : ℝ} (ht : 0 ≤ t) : R t^4 = 1+2*t := by
  rw [show R t^4=(R t^2)^2 by ring,R,max_eq_left ht,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]

theorem dR {t : ℝ} (ht : 0 < t) : HasDerivAt R ((R t)⁻¹^3/2) t := by
  have z : 0 < 1+2*t := by positivity
  have h : HasDerivAt (fun x : ℝ => 1+2*x) 2 t := by
    simpa using (((hasDerivAt_id' t).const_mul 2).const_add 1)
  have d := (h.sqrt z.ne').sqrt (Real.sqrt_pos.mpr z).ne'
  apply (d.congr_of_eventuallyEq (f₁:=R) (by
    filter_upwards [lt_mem_nhds ht] with u hu
    unfold R
    rw [max_eq_left (show 0 ≤ u from le_of_lt hu)])).congr_deriv
  have e : R t ^ 2 = Real.sqrt (1+2*t) := by
    rw [R,max_eq_left ht.le,Real.sq_sqrt (by positivity)]
  have y : Real.sqrt (Real.sqrt (1+2*t)) = R t := by rw [R,max_eq_left ht.le]
  rw [y,← e]
  have n := pos t
  field_simp

def arc (t : ℝ) : Jet where
  k _ := (R t)⁻¹
  dk _ := 0
  ddk _ := 0
  d0 x := hasDerivAt_const x _
  d1 x := hasDerivAt_const x _
  c2 := continuous_const

def wave (r : ℝ) := Complex.exp ((r:ℂ)*Complex.I)

theorem profile (t s : ℝ) : (arc t).T s = wave (s*(R t)⁻¹) := by
  simp [Jet.T,Jet.θ,arc,wave]

theorem cycle (x : ℝ) : wave (x+2*π) = wave x := by
  unfold wave
  push_cast
  rw [add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

/-- Unit initial circle expanding under pure bending, in the same
equal-speed chart as the general estimates. -/
def exampleFlow : Motion where
  p := arc
  γ t s := (R t:ℂ)*(arc t).T s
  base _ := Complex.I
  L t := 2*π*R t
  Lt t := 2*π*((R t)⁻¹^3/2)
  v _ _ := 0
  vs _ _ := 0
  Fs _ _ := 0
  Fss _ _ := 0
  kt t _ := -((R t)⁻¹^3/2)/(R t)^2
  spin _ _ := 0

theorem phase (t q : ℝ) :
    (arc t).T (q*exampleFlow.L t) = wave (q*(2*π)) := by
  rw [profile]
  congr 1
  change q*(2*π*R t)*(R t)⁻¹=q*(2*π)
  have p := pos t
  field_simp

theorem cT : Joint (fun t => (arc t).T) := by
  have c : Joint (fun t s => s*(R t)⁻¹) :=
    continuous_snd.mul ((cR.comp continuous_fst).inv₀ (fun x => (pos _).ne'))
  have d : Continuous wave :=
    ((Complex.continuous_ofReal.mul continuous_const).cexp)
  rw [show (fun t => (arc t).T) = (fun t s => wave (s*(R t)⁻¹))
    from funext fun t => funext (profile t)]
  exact d.comp c

end Round

end

section

open Real MeasureTheory
open scoped Interval

namespace Round

theorem dx (t s : ℝ) :
    HasDerivAt (exampleFlow.γ t) (exampleFlow.T t s) s := by
  apply (((arc t).T_deriv s).const_mul (R t:ℂ)).congr_deriv
  change (R t:ℂ)*(((R t)⁻¹:ℝ) * (Complex.I*(arc t).T s)) = Complex.I*(arc t).T s
  have r : (R t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos t).ne'
  push_cast
  field_simp

theorem dX {t : ℝ} (ht : 0 < t) (q : ℝ) :
    HasDerivAt (fun u => mat exampleFlow.L exampleFlow.γ u q)
      (mat exampleFlow.L exampleFlow.vel t q) t := by
  have e : (fun u => mat exampleFlow.L exampleFlow.γ u q) =
      (fun u => (R u:ℂ)*wave (q*(2*π))) := by
    funext u
    exact congrArg ((R u:ℂ)*·) (phase u q)
  rw [e]
  apply ((dR ht).ofReal_comp.mul_const _).congr_deriv
  change (((R t)⁻¹^3/2:ℝ):ℂ)*wave (q*(2*π)) =
    ((0:ℝ):ℂ)*exampleFlow.T t (q*exampleFlow.L t) -
    ((0+(R t)⁻¹^3/2:ℝ):ℂ)*(Complex.I*(Complex.I*(arc t).T (q*exampleFlow.L t)))
  rw [phase,zero_add,Complex.ofReal_zero,zero_mul,zero_sub,← mul_assoc Complex.I,← pow_two Complex.I,Complex.I_sq]
  ring

theorem solution {S : ℝ} (hS : 0 < S) : Flow exampleFlow S := by
  have c := cR.inv₀ (fun t => (pos t).ne')
  have n : Continuous (fun t => (R t)⁻¹^3/2) := (c.pow 3).div_const _
  have cp : Joint (fun t _ => (R t)⁻¹) := c.comp continuous_fst
  have hp : Joint (fun t _ => (0:ℝ)+(R t)⁻¹^3/2) :=
    continuous_const.add (n.comp continuous_fst)
  refine ⟨hS,fun t _ => mul_pos (by positivity : 0<2*π) (pos t),
    fun _ _ => Complex.norm_I,?_,fun _ _ _ => rfl,fun _ _ _ => rfl,
    (Complex.continuous_ofReal.comp (cR.comp continuous_fst)).mul cT,
    continuous_const.mul cT,cp,hp,continuous_const,cR.const_mul _,n.const_mul _,
    ?_,continuous_const,fun _ _ => continuous_const,fun t _ => dx t,fun _ _ s => hasDerivAt_const s _,
    fun t _ s => hasDerivAt_const s (0+(R t)⁻¹^3/2),fun _ _ s => hasDerivAt_const s _,
    fun _ ht => (dR ht.1).const_mul _,?_,fun t ht _ => (dR ht.1).inv (pos t).ne',
    fun _ ht => dX ht.1⟩
  · intro t _ s
    change (R t:ℂ)*(arc t).T (s+2*π*R t) = (R t:ℂ)*(arc t).T s
    rw [profile,profile,show (s+2*π*R t)*(R t)⁻¹ = s*(R t)⁻¹+2*π by
      have b := pos t
      field_simp,cycle]
  · exact (n.neg.div (cR.pow 2) (fun t => (sq_pos_of_pos (pos t)).ne')).comp continuous_fst
  · intro t _ q
    have e : (fun u => mat exampleFlow.L exampleFlow.T u q) =
        fun _ => Complex.I*wave (q*(2*π)) :=
      funext fun u => congrArg (Complex.I*·) (phase u q)
    rw [e]
    exact (hasDerivAt_const t _).congr_deriv (by
      change (0:ℂ) = ((0:ℝ):ℂ)*_
      rw [Complex.ofReal_zero,zero_mul])

theorem equalities {t : ℝ} (ht : 0 ≤ t) :
    (exampleFlow.energy t)*(exampleFlow.L t) = 2*π^2 ∧
    (2*π)^2*(exampleFlow.energy t)^2 = (exampleFlow.L t)^3*exampleFlow.diss t ∧
    ‖exampleFlow.γ t 0‖^4=1+2*t := by
  have e : exampleFlow.energy t = (2*π*R t)*(R t)⁻¹^2/2 := by
    simp [Motion.energy,Jet.energy,exampleFlow,arc]
  have d : exampleFlow.diss t = (2*π*R t)*((R t)⁻¹^3/2)^2 := by
    simp [Motion.diss,Jet.diss,Jet.F,exampleFlow,arc]
  have b : ‖exampleFlow.γ t 0‖ = R t := by
    change ‖(R t:ℂ)*(arc t).T 0‖=_
    rw [norm_mul,(arc t).T_unit,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pos t)]
  have p := pos t
  rw [e,d,b,r4 ht]
  dsimp only [exampleFlow]
  refine ⟨?_,?_,rfl⟩ <;> field_simp

end Round

end

end MigrationGeometry.Stress
