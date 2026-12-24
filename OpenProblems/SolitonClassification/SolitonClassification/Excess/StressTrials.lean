import SolitonClassification.Excess.OscillatorComparison

/-! # Two elementary trial curves from a marked stress maximum -/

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

def pos0 (Z : ℂ) (x : ℝ) := Z*(cos x:ℂ)+(sin x:ℂ)
def vel0 (Z : ℂ) (x : ℝ) := (cos x:ℂ)-Z*(sin x:ℂ)

@[simp] theorem pos_start (Z : ℂ) : pos0 Z 0=Z := by simp [pos0]
@[simp] theorem vel_start (Z : ℂ) : vel0 Z 0=1 := by simp [vel0]

theorem dpos0 (Z : ℂ) (x : ℝ) : HasDerivAt (pos0 Z) (vel0 Z x) x := by
  apply (((Real.hasDerivAt_cos x).ofReal_comp.const_mul Z).add
    (Real.hasDerivAt_sin x).ofReal_comp).congr_deriv
  rw [vel0,Complex.ofReal_neg]
  ring

theorem dvel0 (Z : ℂ) (x : ℝ) : HasDerivAt (vel0 Z) (-pos0 Z x) x := by
  apply ((Real.hasDerivAt_cos x).ofReal_comp.sub
    ((Real.hasDerivAt_sin x).ofReal_comp.const_mul Z)).congr_deriv
  rw [pos0,Complex.ofReal_neg]
  ring

theorem freeTrial (p : 0≤a) (g : ∀ t ∈ Icc 0 X, ‖(d.z.D-1)*d.U t‖≤a) :
    Trial d a X (pos0 (d.U 0)) (vel0 (d.U 0)) := by
  refine ⟨p,pos_start _,vel_start _,fun t _ => dpos0 _ _,fun t i => ⟨_,dvel0 _ _,?_⟩⟩
  simpa only [Dial.force,neg_add_cancel,add_zero,sub_mul,one_mul] using g t i

theorem pos0_near (Z : ℂ) (x : ℝ) : ‖pos0 Z x-(sin x:ℂ)‖≤‖Z‖ := by
  rw [pos0,add_sub_cancel_right,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)

theorem vel0_near (Z : ℂ) (x : ℝ) : ‖vel0 Z x-(cos x:ℂ)‖≤‖Z‖ := by
  rw [vel0,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)

theorem vel0_re (Z : ℂ) (x : ℝ) : (vel0 Z x).re=cos x-Z.re*sin x := by
  simp [vel0,-Complex.ofReal_cos,-Complex.ofReal_sin]

end

/-! ## First order response to a rotated force -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

open Complex (I)

def pos1 (Z : ℂ) (b x : ℝ) :=
  pos0 Z x+(↑(b/2*(x*cos x-sin x)):ℂ)*I
def vel1 (Z : ℂ) (b x : ℝ) :=
  vel0 Z x-(↑(b/2*x*sin x):ℂ)*I

theorem dpos1 (Z : ℂ) (b x : ℝ) : HasDerivAt (pos1 Z b) (vel1 Z b x) x := by
  apply ((dpos0 Z x).add (((((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)).sub
    (Real.hasDerivAt_sin x)).const_mul (b/2)).ofReal_comp.mul_const I)).congr_deriv
  unfold vel1
  push_cast
  ring

theorem dvel1 (Z : ℂ) (b x : ℝ) :
    HasDerivAt (vel1 Z b) (-pos1 Z b x-(b:ℂ)*I*(sin x:ℂ)) x := by
  apply ((dvel0 Z x).sub (((hasDerivAt_const_mul (b/2)).mul
    (Real.hasDerivAt_sin x)).ofReal_comp.mul_const I)).congr_deriv
  unfold pos1
  push_cast
  ring

theorem linearTrial (p : 0≤a)
    (g : ∀ t ∈ Icc 0 X, ‖(d.z.D-1)*d.U t-(b:ℂ)*I*(sin t:ℂ)‖≤a) :
    Trial d a X (pos1 (d.U 0) b) (vel1 (d.U 0) b) := by
  refine ⟨p,by simp [pos1],by simp [vel1],fun t _ => dpos1 _ _ _,
    fun t i => ⟨_,dvel1 _ _ _,?_⟩⟩
  rw [Dial.force,show -pos1 (d.U 0) b t-↑b*I*↑(sin t)+pos1 (d.U 0) b t=
    -(↑b*I*↑(sin t)) by abel,←sub_eq_add_neg]
  simpa only [sub_mul,one_mul] using g t i

theorem vel1_re (Z : ℂ) (b x : ℝ) : (vel1 Z b x).re=cos x-Z.re*sin x := by
  rw [vel1,Complex.sub_re,vel0_re]
  simp

theorem vel1_im (Z : ℂ) (b x : ℝ) : (vel1 Z b x).im= -(Z.im+b*x/2)*sin x := by
  simp [vel1,vel0,-Complex.ofReal_cos,-Complex.ofReal_sin]
  ring

theorem pos1_re (Z : ℂ) (b x : ℝ) : (pos1 Z b x).re=Z.re*cos x+sin x := by
  simp [pos1,pos0,-Complex.ofReal_cos,-Complex.ofReal_sin]

end

/-! ## Uniform residuals in the two generator normalizations -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

open Complex (I)

theorem dilation_error (p : Profile) : ‖(p.a:ℂ)-1‖≤p.b^2 := by
  rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr p.a_le)]
  rcases p.normalized with h|h
  · nlinarith only [h,mul_nonneg p.ap.le (sub_nonneg.mpr p.a_le)]
  · rw [h];simpa using sq_nonneg p.b

theorem gen_error (p : Profile) : ‖p.D-1‖≤2*|p.b| := by
  rw [Profile.D,add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr p.a_le)]
  linarith only [p.lower_a]

theorem residual_error (p : Profile) (u : ℂ) (x : ℝ) :
    ‖(p.D-1)*u-(p.b:ℂ)*I*(sin x:ℂ)‖≤p.b^2*‖u‖+|p.b| *‖u-(sin x:ℂ)‖ := by
  rw [Profile.D,show (↑p.a+↑p.b*I-1)*u-↑p.b*I*↑(sin x)=
    (↑p.a-1)*u+↑p.b*I*(u-↑(sin x)) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right (dilation_error p) (norm_nonneg _)) le_rfl

def placeBound := |Profile.radiusBound/D|+1
theorem place_large : 1≤placeBound := le_add_of_nonneg_left (abs_nonneg _)

theorem start_dial (p : Profile) (i : e^2=1) (l : 0<κ) (h : κ≤1) :
    (dial p i l h).U 0=(e:ℂ)*initial p := by
  rw [Dial.U,Dial.time_zero]
  exact Peak.origin p i

theorem place_bound (p : Profile) (i : e^2=1) (l : 0<κ) (h : κ≤1) (x : ℝ) :
    ‖(dial p i l h).U x‖≤placeBound := by
  rw [Dial.U,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos D_pos]
  exact (div_le_div_of_nonneg_right (Peak.position p i _) D_pos.le).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

theorem peak_free (p : Profile) (i : e^2=1) (l : 0<κ) (h : κ≤1) (X : ℝ) :
    let d := dial p i l h
    Trial d (2*|p.b| *placeBound) X (pos0 (d.U 0)) (vel0 (d.U 0)) := by
  have r := zero_le_one.trans place_large
  apply freeTrial (by positivity)
  intro t _
  rw [norm_mul]
  exact mul_le_mul (gen_error p) (place_bound p i l h t) (norm_nonneg _) (by positivity)

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.freeTrial
#print axioms ClosedSimilarity.Limits.Excess.linearTrial
#print axioms ClosedSimilarity.Limits.Excess.vel1_im
#print axioms ClosedSimilarity.Limits.Excess.pos1_re
#print axioms ClosedSimilarity.Limits.Excess.gen_error
#print axioms ClosedSimilarity.Limits.Excess.residual_error
#print axioms ClosedSimilarity.Limits.Excess.peak_free
