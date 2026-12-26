import SolitonClassification.Excess.WindingLaw

/-! # Actual angle increment on compact subintervals of a diameter traversal -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section
namespace Winding
open Spiral Spiral.Frame
variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {v : Vector4} {f y : ℕ → ℝ} {φ : ℕ → ℕ}
variable {e s t a b q r σ τ M C : ℝ} {p : Profile} {i : e^2=1} {E : ℂ}
variable {z : ℂ} {d : Layer}

/-- Signed oscillator correction in the interval [-π/2,π/2]. -/
def alpha (v : Vector4) := -(stressVector v).arg

theorem alpha_bound (v : Vector4) : |alpha v|≤π/2 := by
  rw [alpha,abs_neg,Complex.abs_arg_le_pi_div_two_iff]
  have u : (stressVector v).re=v 0^2/2 := by simp [stressVector,sq]
  rw [u]
  positivity

theorem polar (z : ℂ) : (‖z‖:ℂ)*Limits.spin z.arg=z := Complex.norm_mul_exp_arg_mul_I _

theorem polar_stress (u : ‖z‖=1) (l : 0<(-layerStress d t z).re) :
    Limits.spin (-layerStress d t z).arg= -(Limits.spin (stressVector (d.z t)).arg*z) := by
  let H := -layerStress d t z
  have m : H≠0 := by
    intro r
    exact l.ne (congrArg Complex.re r.symm)
  have n := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr m)
  apply mul_left_cancel₀ n
  rw [polar,show ‖H‖=d.weight t by rw [norm_neg,layer_norm d t u]]
  rw [Layer.weight,Complex.ofReal_mul,Complex.ofReal_pow,←stress_norm,
    mul_neg,mul_assoc,←mul_assoc _ (Limits.spin _),polar,←mul_assoc]
  rfl

theorem real_stress (u : a∈Ioo (-π) π) (k : Limits.spin a= -z) (v : ‖z‖=1)
    (h : 0<(-layerStress d t z).re) :
    a-alpha (d.z t)=(-layerStress d t z).arg := by
  let H := -layerStress d t z
  have i := abs_le.mp (alpha_bound (d.z t))
  have j := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr h.le)
  have b : Limits.spin (a-alpha (d.z t))=Limits.spin H.arg := by
    rw [alpha,sub_neg_eq_add,spin_add,k,polar_stress v h,neg_mul,mul_comm]
  apply sub_eq_zero.mp
  apply spin_eq_one_near (by linarith only [u.1,i.2,j.2]) (by linarith only [u.2,i.1,j.1])
  have n : Limits.spin H.arg≠0 := norm_ne_zero_iff.mp ((spin_unit _).trans_ne one_ne_zero)
  exact mul_right_cancel₀ n ((spin_sub _ _).trans (b.trans (one_mul _).symm))

end Winding

end

/-! ## A lift anchored at the fixed interior point on the radial segment -/

section
namespace Winding
open Spiral Spiral.Frame
variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {v : Vector4} {f y : ℕ → ℝ} {φ : ℕ → ℕ}
variable {e s t a b q r σ τ M C : ℝ} {p : Profile} {i : e^2=1} {E : ℂ}
variable {z : ℂ} {d : Layer}

def startTime (p : Profile) (e : ℝ) := clock p e (-(ρ/2))
def startArg (p : Profile) (e : ℝ) (E : ℂ) := (aligned p E (startTime p e)).arg
def initialLift (p : Profile) (e : ℝ) (E : ℂ) (t : ℝ) :=
  angle p E (startTime p e) (clock p e t)

theorem initial_cont (p : Profile) (e : ℝ) (E : ℂ) : Continuous (initialLift p e E) := by
  apply (angle_cont p E _).comp
  unfold clock Profile.arcAt parameter
  fun_prop

theorem start_arg (g : Short P Y W) (i : e^2=1) :
    Tendsto (fun n => startArg (P n) e (W 0)) atTop (𝓝 0) := by
  have b : -(ρ/2)<0 := neg_lt_zero.mpr (_root_.half_pos ρ_pos)
  have a := radial (y:=fun _ => -(ρ/2)) g i ⟨le_rfl,b⟩ tendsto_const_nhds
  have l := (Complex.continuousAt_arg (x:=1) (Or.inl (by simp))).tendsto.comp a
  rw [Complex.arg_one] at l
  exact l

theorem EndData.in_sector (k : EndData P Y W i f v σ)
    (l : Tendsto y atTop (𝓝 t)) (j : t∈Ioo 0 Ray.endTime) :
    ∀ᶠ n in atTop, initialLift (P n) e (W 0) (y n)-σ*π ∈ Ioo (-π) π := by
  have a : ∀ᶠ n in atTop, initialLift (P n) e (W 0) (-(ρ/2)) ∈ Ioo (-π) π := by
    filter_upwards [(start_arg k.short i).eventually
      (isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-π) π from ⟨neg_lt_zero.mpr pi_pos,pi_pos⟩))]
      with n h
    rw [initialLift,←startTime,angle_init]
    exact h
  obtain ⟨u,r,s⟩ := exists_between j.2
  have b := k.sector (fun n => initial_cont (P n) e (W 0))
    (fun n x => realizes _ k.short.peak _ _) a ⟨j.1.trans r,s⟩
  filter_upwards [b,k.track.center.eventually_lt l j.1,l.eventually_lt_const r] with n d h m
  exact d _ ⟨h.le,m.le⟩
end Winding

end

/-! ## A moving interior observation and the actual integral of curvature -/

section
namespace Winding
open Spiral Spiral.Frame
variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {v : Vector4} {f y : ℕ → ℝ} {φ : ℕ → ℕ}
variable {e s t a b q r σ τ M C : ℝ} {p : Profile} {i : e^2=1} {E : ℂ}
variable {z : ℂ} {d : Layer}

def increment (p : Profile) (e t : ℝ) := ∫ x in startTime p e..clock p e t,p.c.k x

theorem lift_increment (p : Profile) (E : ℂ) (e t : ℝ) :
    initialLift p e E t=increment p e t+startArg p e E := by
  rw [initialLift,angle,cumulative_sub p.curvature_cont];rfl

namespace EndData
variable (k : EndData P Y W i f v σ)
include k

theorem angle_law (l : Tendsto y atTop (𝓝 t)) (j : t∈Ioo 0 Ray.endTime) :
    Tendsto (fun n => increment (P n) e (y n)-σ*π-alpha (sample (P n) e (y n)))
      atTop (𝓝 0) := by
  let H := fun n => -layerStress (chart (P n) e i) (y n) (tangent (P n) e (W 0) (y n))
  have r := Ray.height_pos j
  have w : Tendsto H atTop (𝓝 (Ray.waveHeight t:ℂ)) := by
    have a := ((k.short.stress i (Ioo_subset_Icc_self j)).comp (tendsto_id.prodMk l)).neg
    simp only [Function.comp_def,id_eq,neg_neg] at a
    exact a
  have a := (Complex.continuousAt_arg
    (x:=↑(Ray.waveHeight t)) (Or.inl r)).tendsto.comp w
  rw [Complex.arg_ofReal_of_nonneg r.le] at a
  have g := a.sub (start_arg k.short i)
  rw [sub_zero] at g
  apply g.congr'
  filter_upwards [k.in_sector l j,((Complex.continuous_re.tendsto _).comp w).eventually_const_lt r]
    with n h b
  have u : Limits.spin (initialLift (P n) e (W 0) (y n)-σ*π) =
      -tangent (P n) e (W 0) (y n) := by
    rw [opposite k.sign.sq,initialLift,realizes _ k.short.peak,aligned_at]
  have z := real_stress (d:=chart (P n) e i) (t:=y n) h u
    (tangent_norm _ _ k.short.peak _) b
  rw [lift_increment] at z
  change (H n).arg - _=_
  change _-alpha (sample (P n) e (y n))=(H n).arg at z
  rw [←z]
  ring

theorem uniform (u : 0<a) (h : b<Ray.endTime) (r : 0<q) :
    ∀ᶠ n in atTop, ∀ x∈Icc a b,
      |increment (P n) e x-σ*π-alpha (sample (P n) e x)|<q := by
  apply on_intervals tendsto_const_nhds tendsto_const_nhds
  intro φ j t m y _ l
  have d := ((k.sub j).angle_law l ⟨u.trans_le m.1,m.2.trans_lt h⟩).abs
  rw [abs_zero] at d
  exact d.eventually_lt_const r

end EndData
end Winding

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.Winding.alpha_bound
#print axioms ClosedSimilarity.Limits.Excess.Winding.real_stress
#print axioms ClosedSimilarity.Limits.Excess.Winding.start_arg
#print axioms ClosedSimilarity.Limits.Excess.Winding.EndData.in_sector
#print axioms ClosedSimilarity.Limits.Excess.Winding.EndData.angle_law
#print axioms ClosedSimilarity.Limits.Excess.Winding.EndData.uniform
