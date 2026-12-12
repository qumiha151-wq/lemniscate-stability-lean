import LengthGrowth.ActualFlow.TailPlane

noncomputable section
namespace LengthGrowth.RotatingFront.Tail

/-- The damped oscillator with quadratic factor λ² + 2a λ + v.
Changing the sign of a gives the other invariant plane. -/
structure Block where
  w : ℝ
  a : ℝ
  v : ℝ
  r : ℝ
  sw : |w| ≤ 12/100
  sa : |a| ≤ 1/3
  lo : 6/5 ≤ v
  hi : v ≤ 8/5
  lo' : 6/5 ≤ r
  hi' : r ≤ 8/5
  hs : v+r=5/2+4*a^2
  hp : v*r=2
  hw : 2*a*(r-v)=w

namespace Block
variable (d : Block)

def opposite : Block where
  w := d.w
  a := -d.a
  v := d.r
  r := d.v
  sw := d.sw
  sa := by simpa using d.sa
  lo := d.lo'
  hi := d.hi'
  lo' := d.lo
  hi' := d.hi
  hs := by rw [neg_sq, add_comm]; exact d.hs
  hp := by rw [mul_comm]; exact d.hp
  hw := by rw [← d.hw]; ring

def b := Real.sqrt (d.v-d.a^2)

theorem b_ge : 1 ≤ d.b := by
  have h := d.sa
  have ha : d.a^2 ≤ 1/9 := by nlinarith only [sq_abs d.a,abs_nonneg d.a,h]
  unfold b
  apply Real.le_sqrt_of_sq_le
  linarith only [ha,d.lo]

theorem b_pos : 0 < d.b := lt_of_lt_of_le zero_lt_one d.b_ge
theorem b_sq : d.a^2-d.v = -(d.b^2) := by
  have h := d.sa
  have ha : d.a^2 ≤ 1/9 := by nlinarith only [sq_abs d.a,abs_nonneg d.a,h]
  unfold b
  rw [Real.sq_sqrt (by linarith only [ha,d.lo])]
  ring

def incl := includePlane d.w d.a d.v
def gen := J d.a d.v

theorem genSq (x : V2) : d.gen (d.gen x) = (-(d.b^2)) • x := by
  rw [← d.b_sq]
  exact J_sq _ _ _

theorem inter (x : V2) :
    linear d.w (d.incl x) = d.incl (d.gen x - d.a • x) :=
  intertwine _ _ _ _ d.hs d.hp d.hw x

theorem incl_le (x : V2) : ‖d.incl x‖ ≤ 3*‖x‖ :=
  incl_bound d.sw d.sa (by linarith only [d.lo]) d.hi x

theorem gen_le (x : V2) : ‖d.gen x‖ ≤ 3*‖x‖ :=
  J_bound d.sa (abs_le.mpr ⟨by linarith only [d.lo],d.hi⟩) x

def wave (t : ℝ) : V2 →L[ℝ] V2 :=
  Real.exp (-d.a*t) •
    (Real.cos (d.b*t) • ContinuousLinearMap.id ℝ V2 + (Real.sin (d.b*t)/d.b) • d.gen)

theorem wave_app (t : ℝ) (x : V2) :
    d.wave t x = Real.exp (-d.a*t) •
      (Real.cos (d.b*t) • x + (Real.sin (d.b*t)/d.b) • d.gen x) := rfl

theorem wave_zero (x : V2) : d.wave 0 x = x := by simp [wave_app]

theorem wave_group (t s : ℝ) (x : V2) :
    d.wave t (d.wave s x) = d.wave (t+s) x := by
  rw [d.wave_app, d.wave_app s, d.wave_app (t+s),map_smul,map_add,
    map_smul,map_smul,d.genSq,mul_add,mul_add,Real.exp_add,Real.cos_add,Real.sin_add]
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  have h := d.b_pos.ne'
  field_simp
  ring

theorem wave_bound (t : ℝ) (x : V2) :
    ‖d.wave t x‖ ≤ 4*Real.exp (-d.a*t)*‖x‖ := by
  have hsin : |Real.sin (d.b*t)/d.b| ≤ 1 := by
    rw [abs_div,abs_of_pos d.b_pos,div_le_iff₀ d.b_pos,one_mul]
    exact (Real.abs_sin_le_one _).trans d.b_ge
  rw [d.wave_app,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_comm 4,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  have hc := mul_le_of_le_one_left (norm_nonneg x) (Real.abs_cos_le_one (d.b*t))
  have hs := mul_le_of_le_one_left (norm_nonneg (d.gen x)) hsin
  linarith only [hc,hs,d.gen_le x]

theorem wave_deriv (t : ℝ) :
    HasDerivAt d.wave (d.gen.comp (d.wave t)-d.a • d.wave t) t := by
  have h := (hasDerivAt_id' t).const_mul d.b
  have hc := h.cos.smul_const (ContinuousLinearMap.id ℝ V2)
  have hs := (h.sin.div_const d.b).smul_const d.gen
  have he := ((hasDerivAt_id' t).const_mul (-d.a)).exp
  apply (he.smul (hc.add hs)).congr_deriv
  apply ContinuousLinearMap.ext
  intro x
  simp only [Pi.add_apply, ContinuousLinearMap.comp_apply, smul_apply, add_apply, sub_apply,
    ContinuousLinearMap.id_apply,d.wave_app,map_smul,map_add,d.genSq]
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  have h' := d.b_pos.ne'
  field_simp
  ring

def evolve (C : V4 →L[ℝ] V2) (t : ℝ) : V4 →L[ℝ] V4 :=
  d.incl.comp ((d.wave t).comp C)

theorem evolve_deriv (C : V4 →L[ℝ] V2) (t : ℝ) :
    HasDerivAt (d.evolve C) ((linear d.w).comp (d.evolve C t)) t := by
  have h := (hasDerivAt_const t d.incl).clm_comp
    ((d.wave_deriv t).clm_comp (hasDerivAt_const t C))
  apply h.congr_deriv
  apply ContinuousLinearMap.ext
  intro x
  simp [evolve,d.inter]
end Block

end LengthGrowth.RotatingFront.Tail
#print axioms LengthGrowth.RotatingFront.Tail.Block.evolve_deriv
