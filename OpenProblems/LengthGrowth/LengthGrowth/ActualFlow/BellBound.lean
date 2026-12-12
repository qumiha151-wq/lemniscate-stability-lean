import LengthGrowth.ActualFlow.ReadBell

/-! Spatial estimates on a fixed reference slice. The two scales track
a uniform bound and a square integral. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {L A B H U : ℝ} {f g j k : ℝ → ℝ}

structure PointCap (L A : ℝ) (f : ℝ → ℝ) : Prop where
  nn : 0 ≤ A
  cont : Continuous f
  bound : ∀ x ∈ Icc 0 L, |f x| ≤ A

structure NormCap (L A : ℝ) (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  bound : endNorm L f ≤ A

theorem NormCap.nn (h : NormCap L A f) : 0 ≤ A := (endNorm_nonneg _ _).trans h.bound

theorem PointCap.mono (h : PointCap L A f) (hA : A ≤ B) : PointCap L B f :=
  ⟨h.nn.trans hA,h.cont,fun x hx => (h.bound x hx).trans hA⟩

theorem NormCap.mono (h : NormCap L A f) (hA : A ≤ B) : NormCap L B f :=
  ⟨h.cont,h.bound.trans hA⟩

theorem PointCap.neg (h : PointCap L A f) : PointCap L A (-f) :=
  ⟨h.nn,h.cont.neg,fun x hx => by simpa only [Pi.neg_apply,abs_neg] using h.bound x hx⟩

theorem NormCap.neg (h : NormCap L A f) : NormCap L A (-f) :=
  ⟨h.cont.neg,by simpa only [endNorm,Pi.neg_apply,neg_sq] using h.bound⟩

theorem PointCap.add (h : PointCap L A f) (r : PointCap L B g) :
    PointCap L (A+B) (f+g) :=
  ⟨add_nonneg h.nn r.nn,h.cont.add r.cont,fun x hx =>
    (abs_add_le _ _).trans (add_le_add (h.bound x hx) (r.bound x hx))⟩

theorem NormCap.add (h : NormCap L A f) (r : NormCap L B g) : NormCap L (A+B) (f+g) :=
  ⟨h.cont.add r.cont,(end_norm_add (read_mem h.cont L) (read_mem r.cont L)).trans
    (add_le_add h.bound r.bound)⟩

theorem PointCap.mul (h : PointCap L A f) (r : PointCap L B g) :
    PointCap L (A*B) (f*g) := by
  refine ⟨mul_nonneg h.nn r.nn,h.cont.mul r.cont,fun x hx => ?_⟩
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul (h.bound x hx) (r.bound x hx) (abs_nonneg _) h.nn

theorem PointCap.act (h : PointCap L A f) (r : NormCap L B g) :
    NormCap L (A*B) (f*g) := by
  refine ⟨h.cont.mul r.cont,?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left r.bound h.nn)
  apply (sq_le_sq₀ (endNorm_nonneg _ _) (mul_nonneg h.nn (endNorm_nonneg _ _))).mp
  rw [mul_pow]
  unfold endNorm
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),← integral_const_mul]
  have hi := read_mem (h.cont.mul r.cont) L
  have hj := read_mem r.cont L
  refine integral_mono_ae ((memLp_two_iff_integrable_sq hi.1).mp hi)
    (((memLp_two_iff_integrable_sq hj.1).mp hj).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Pi.mul_apply,mul_pow]
  exact mul_le_mul_of_nonneg_right (by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h.bound x
      (Ioc_subset_Icc_self hx)) 2) (sq_nonneg _)

theorem PointCap.norm (h : PointCap L A f) (hL : 0 ≤ L) :
    NormCap L (A * Real.sqrt L) f := by
  have he : NormCap L (Real.sqrt L) (1 : ℝ → ℝ) := by
    refine ⟨continuous_const,?_⟩
    rw [endNorm,← intervalIntegral.integral_of_le hL]
    simp
  simpa only [mul_one] using h.act he

def bellPrim (f g : ℝ → ℝ) (x : ℝ) := ∫ y in (0:ℝ)..x, f y*g y

theorem NormCap.prim (h : NormCap L A f) (r : NormCap L B g) :
    PointCap L (A*B) (bellPrim f g) := by
  have hi : Continuous (fun y => f y*g y) := h.cont.mul r.cont
  refine ⟨mul_nonneg h.nn r.nn,?_,fun x hx => ?_⟩
  · exact (moving_integral (f := fun _ y => f y * g y)
      (hi.comp continuous_snd)).comp ((continuous_const (y := (0:ℝ))).prodMk continuous_id)
  have ha := read_mem h.cont.abs L
  have hb := read_mem r.cont.abs L
  have hs := end_integral_bound (F := fun t => f t*g t) zero_le_one
    hi.aestronglyMeasurable ha hb (Eventually.of_forall fun t => by simp [abs_mul])
  simp only [one_mul,endNorm,sq_abs] at hs
  rw [bellPrim,intervalIntegral.integral_of_le hx.1]
  refine abs_integral_le_integral_abs.trans (le_trans ?_
    (hs.2.trans (mul_le_mul h.bound r.bound (endNorm_nonneg _ _) h.nn)))
  refine setIntegral_mono_set (μ := volume) hs.1.abs (Eventually.of_forall fun _ =>
    abs_nonneg _) (Eventually.of_forall fun _ hy => ⟨hy.1,hy.2.trans hx.2⟩)


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.PointCap.act
#print axioms LengthGrowth.RotatingFront.Rows.Join.NormCap.prim
