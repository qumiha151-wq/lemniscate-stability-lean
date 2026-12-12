import LengthGrowth.ActualFlow.ShortLateRows

noncomputable section
open Real Set
namespace LengthGrowth.RotatingFront.Short
open Tail Matching RealPlanes

/-- Compare a vector with a scalar primitive without differentiating the
maximum norm. Both signs of each coordinate give scalar inequalities. -/
theorem sub_growth {a b : ℝ} (hab : a ≤ b)
    {V : ℝ → V4} {F : ℝ → ℝ} (hc : ContinuousOn V (Icc a b))
    (hf : ContinuousOn F (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ v w, HasDerivAt V v t ∧ HasDerivAt F w t ∧ ‖v‖ ≤ w) :
    ‖V b‖ ≤ ‖V a‖ + (F b - F a) := by
  have comp (i : Fin 4) : |V b i| ≤ ‖V a‖ + (F b - F a) := by
    have cv := (continuous_apply i).comp_continuousOn hc
    have pos : F a - V a i ≤ F b - V b i := by
      apply nondecreasing hab (hf.sub cv)
      intro t ht
      obtain ⟨v,w,hv,hw,le⟩ := hd t ht
      exact ⟨_,hw.sub (hasDerivAt_pi.mp hv i),
        sub_nonneg.mpr ((le_abs_self _).trans ((coord4 v i).trans le))⟩
    have neg : F a + V a i ≤ F b + V b i := by
      apply nondecreasing hab (hf.add cv)
      intro t ht
      obtain ⟨v,w,hv,hw,le⟩ := hd t ht
      exact ⟨_,hw.add (hasDerivAt_pi.mp hv i), by
        linarith only [le,coord4 v i,neg_le_abs (v i)]⟩
    apply abs_le.mpr
    constructor <;> linarith only [pos,neg,(abs_le.mp (coord4 (V a) i)).1,
      (abs_le.mp (coord4 (V a) i)).2]
  exact le4 (comp 0) (comp 1) (comp 2) (comp 3)

variable {α : ℝ} (H : Root seedW α)

/-- Observation at lag u past a target T, transported back to time s. -/
def transport (T u : ℝ) (e : ℝ → V4) (s : ℝ) : V4 :=
  exp (-α*u) • H.model.flow (u+(T-s)) (e s)

theorem transport_cont {a T : ℝ} (u : ℝ) {e : ℝ → V4} (he : ContinuousOn e (Icc a T)) :
    ContinuousOn (transport H T u e) (Icc a T) := by
  have h : Continuous H.model.flow :=
    continuous_iff_continuousAt.mpr fun t => (H.model.flow_deriv t).continuousAt
  exact (continuousOn_const (c := exp (-α*u))).smul
    ((h.comp_continuousOn (by fun_prop : ContinuousOn (fun s => u+(T-s)) (Icc a T))).clm_apply he)

theorem transport_start {a T u : ℝ} (ha : a ≤ T) (hu : 0 ≤ u) (e : ℝ → V4) :
    ‖transport H T u e a‖ ≤ exp (α*(T-a)) * (late H).rho (e a) := by
  have eq : transport H T u e a = exp (α*(T-a)) • observe H (u+(T-a)) (e a) := by
    unfold transport observe
    rw [smul_apply, smul_smul, ←exp_add]
    congr 2
    ring
  rw [eq,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (observe_le H _ (by linarith)) (exp_pos _).le

theorem transport_end {T u : ℝ} (e : ℝ → V4) :
    transport H T u e T = observe H u (e T) := by
  simp [transport,observe]

theorem transport_deriv {e : ℝ → V4} {s : ℝ} {v : V4} (he : HasDerivAt e v s)
    (T u : ℝ) :
    HasDerivAt (transport H T u e)
      (exp (-α*u) • H.model.flow (u+(T-s)) (v-linear seedW (e s))) s := by
  have h := ((hasDerivAt_id' s).const_sub T).const_add u
  have d := (H.model.flow_deriv (u+(T-s))).scomp s h
  apply (((d.clm_apply he).const_smul (exp (-α*u)))).congr_deriv
  simp only [map_sub,commute H,neg_smul,one_smul]
  change exp (-α*u) • (-(linear seedW (H.model.flow (u+(T-s)) (e s))) + H.model.flow (u+(T-s)) v) =
    exp (-α*u) • (H.model.flow (u+(T-s)) v - linear seedW (H.model.flow (u+(T-s)) (e s)))
  congr 1
  abel

theorem transport_norm {s T u : ℝ} (hs : s ≤ T) (hu : 0 ≤ u) (v : V4) :
    ‖exp (-α*u) • H.model.flow (u+(T-s)) v‖ ≤ exp (α*(T-s)) * (6*‖v‖) := by
  rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  apply (mul_le_mul_of_nonneg_left (H.forward v (by linarith : 0 ≤ u+(T-s)))
    (exp_pos _).le).trans
  rw [←mul_assoc,mul_left_comm,←exp_add,
    show -α*u+α*(u+(T-s))=α*(T-s) by ring]
  exact le_of_eq (by ring)

end LengthGrowth.RotatingFront.Short
#print axioms LengthGrowth.RotatingFront.Short.transport_deriv
