import LengthGrowth.ActualFlow.JoinLarge
import LengthGrowth.ActualFlow.JoinVolterra

/-! Moving test functions and their time derivatives in the two charts.
At time zero the cutoff need not be differentiable by itself. The product
can use the affine extension of the length, since the test vanishes in the past. -/

noncomputable section
open Filter Set Topology
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

structure Test (a w : ℝ) where
  f : ℝ × ℝ → ℂ
  smooth : ContDiff ℝ 1 f
  M : ℝ
  pos : 1 ≤ M
  off : ∀ t x : ℝ, t ≤ 0 ∨ M ≤ t ∨ x ≤ 0 ∨ lengthAt a w t ≤ x →
    f (t,x) = 0 ∧ fderiv ℝ f (t,x) = 0

namespace Test

variable {a w : ℝ} (z : Test a w)

def dt (t x : ℝ) : ℂ := fderiv ℝ z.f (t,x) (1,0)
def dx (t x : ℝ) : ℂ := fderiv ℝ z.f (t,x) (0,1)

def left (t x : ℝ) : ℂ := (cutoff (lengthAt a w t) x : ℂ) * z.f (t,x)

def right (t y : ℝ) : ℂ :=
  (cutoff (lengthAt a w t) y : ℂ) * z.f (t,lengthAt a w t-y)

def dleft (t x : ℝ) : ℂ :=
  (rate (lengthAt a w t) w x : ℂ) * z.f (t,x) +
    (cutoff (lengthAt a w t) x : ℂ) * z.dt t x

def dright (t y : ℝ) : ℂ :=
  (rate (lengthAt a w t) w y : ℂ) * z.f (t,lengthAt a w t-y) +
    (cutoff (lengthAt a w t) y : ℂ) *
      (z.dt t (lengthAt a w t-y) + (w:ℂ) * z.dx t (lengthAt a w t-y))

theorem dt_deriv (t x : ℝ) : HasDerivAt (fun r => z.f (r,x)) (z.dt t x) t :=
  (z.smooth.differentiable one_ne_zero (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

theorem dx_deriv (t x : ℝ) : HasDerivAt (fun y => z.f (t,y)) (z.dx t x) x :=
  (z.smooth.differentiable one_ne_zero (t,x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))

theorem dt_cont : Continuous (Function.uncurry z.dt) :=
  (z.smooth.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := ((1,0) : ℝ × ℝ)))

theorem dx_cont : Continuous (Function.uncurry z.dx) :=
  (z.smooth.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := ((0,1) : ℝ × ℝ)))

private theorem size (ha : 1 ≤ a) (hw : 0 ≤ w) (t : ℝ) : 1 ≤ lengthAt a w t :=
  ha.trans (le_add_of_nonneg_right (mul_nonneg hw (le_max_right _ _)))

private theorem flip_cont (a w : ℝ) :
    Continuous (fun p : ℝ × ℝ => (p.1, lengthAt a w p.1-p.2)) :=
  continuous_fst.prodMk (((length_cont a w).comp continuous_fst).sub continuous_snd)

theorem left_cont (ha : 1 ≤ a) (hw : 0 ≤ w) : Continuous (Function.uncurry z.left) :=
  (Complex.continuous_ofReal.comp (cutoff_cont (length_cont a w) (size ha hw))).mul
    z.smooth.continuous

theorem right_cont (ha : 1 ≤ a) (hw : 0 ≤ w) : Continuous (Function.uncurry z.right) :=
  (Complex.continuous_ofReal.comp (cutoff_cont (length_cont a w) (size ha hw))).mul
    (z.smooth.continuous.comp (flip_cont a w))

theorem dleft_cont (ha : 1 ≤ a) (hw : 0 ≤ w) : Continuous (Function.uncurry z.dleft) :=
  ((Complex.continuous_ofReal.comp (rate_cont (length_cont a w) (size ha hw) w)).mul
    z.smooth.continuous).add
    ((Complex.continuous_ofReal.comp (cutoff_cont (length_cont a w) (size ha hw))).mul z.dt_cont)

theorem dright_cont (ha : 1 ≤ a) (hw : 0 ≤ w) : Continuous (Function.uncurry z.dright) :=
  ((Complex.continuous_ofReal.comp (rate_cont (length_cont a w) (size ha hw) w)).mul
    (z.smooth.continuous.comp (flip_cont a w))).add
    ((Complex.continuous_ofReal.comp (cutoff_cont (length_cont a w) (size ha hw))).mul
      ((z.dt_cont.comp (flip_cont a w)).add
        ((continuous_const (y := (w:ℂ))).mul (z.dx_cont.comp (flip_cont a w)))))

private theorem vanish (hw : 0 ≤ w) (t x : ℝ)
    (h : t ≤ 0 ∨ z.M ≤ t ∨ x ≤ 0 ∨ a+w*z.M ≤ x) :
    t ≤ 0 ∨ z.M ≤ t ∨ x ≤ 0 ∨ lengthAt a w t ≤ x := by
  rcases le_total t 0 with ht|ht
  · exact Or.inl ht
  rcases le_total z.M t with hm|hm
  · exact Or.inr (Or.inl hm)
  refine h.imp_right (Or.imp_right (Or.imp_right fun hx => ?_))
  rw [lengthAt,max_eq_left ht]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hm hw) a).trans hx

theorem left_off (hw : 0 ≤ w) (t x : ℝ)
    (h : t ≤ 0 ∨ z.M ≤ t ∨ x ≤ 0 ∨ a+w*z.M ≤ x) :
    z.left t x = 0 ∧ z.dleft t x = 0 := by
  obtain ⟨hf,hd⟩ := z.off t x (z.vanish hw t x h)
  simp [left,dleft,dt,hf,hd]

theorem right_off (hw : 0 ≤ w) (t y : ℝ)
    (h : t ≤ 0 ∨ z.M ≤ t ∨ y ≤ 0 ∨ a+w*z.M ≤ y) :
    z.right t y = 0 ∧ z.dright t y = 0 := by
  have ho := z.vanish hw t y h
  obtain ⟨hf,hd⟩ := z.off t (lengthAt a w t-y)
    (ho.imp_right (Or.imp_right fun hh => by
      rcases hh with hy|hy
      · exact Or.inr (by linarith)
      · exact Or.inl (sub_nonpos.mpr hy)))
  simp [right,dright,dt,dx,hf,hd]

private theorem affine (a w t : ℝ) : HasDerivAt (fun s => a + w*s) w t := by
  simpa using ((hasDerivAt_id' t).const_mul w).const_add a

theorem left_deriv (ha : 1 ≤ a) (hw : 0 ≤ w) (t x : ℝ) :
    HasDerivAt (fun s => z.left s x) (z.dleft t x) t := by
  rcases lt_or_ge t 0 with ht|ht
  · rw [(z.left_off hw t x (Or.inl ht.le)).2]
    refine (hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with s hs
    exact (z.left_off hw s x (Or.inl hs.le)).1
  have hl : 1 ≤ a+w*t := ha.trans (le_add_of_nonneg_right (mul_nonneg hw ht))
  have d := (cutoff_time (L:=fun s => a+w*s) (t:=t) hl (affine a w t) x).ofReal_comp.mul
    (z.dt_deriv t x)
  rw [dleft,lengthAt,max_eq_left ht]
  refine d.congr_of_eventuallyEq ?_
  filter_upwards with s
  rcases le_total s 0 with h|h
  · simp [left,(z.off s x (Or.inl h)).1]
  · simp [left,lengthAt,max_eq_left h]

theorem right_deriv (ha : 1 ≤ a) (hw : 0 ≤ w) (t y : ℝ) :
    HasDerivAt (fun s => z.right s y) (z.dright t y) t := by
  rcases lt_or_ge t 0 with ht|ht
  · rw [(z.right_off hw t y (Or.inl ht.le)).2]
    refine (hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with s hs
    exact (z.right_off hw s y (Or.inl hs.le)).1
  have hl : 1 ≤ a+w*t := ha.trans (le_add_of_nonneg_right (mul_nonneg hw ht))
  have df := reflected_time (x:=y) (affine a w t)
    (z.smooth.differentiable one_ne_zero (t,a+w*t-y)).hasFDerivAt
  rw [(z.dt_deriv t (a+w*t-y)).deriv,(z.dx_deriv t (a+w*t-y)).deriv] at df
  have d := (cutoff_time (L:=fun s => a+w*s) (t:=t) hl (affine a w t) y).ofReal_comp.mul df
  rw [dright,lengthAt,max_eq_left ht]
  refine d.congr_of_eventuallyEq ?_
  filter_upwards with s
  rcases le_total s 0 with h|h
  · simp [right,(z.off s (lengthAt a w s-y) (Or.inl h)).1,(z.off s (a+w*s-y) (Or.inl h)).1]
  · simp [right,lengthAt,max_eq_left h]

end Test
end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.Test.left_deriv
#print axioms LengthGrowth.RotatingFront.Rows.Join.Test.right_deriv
