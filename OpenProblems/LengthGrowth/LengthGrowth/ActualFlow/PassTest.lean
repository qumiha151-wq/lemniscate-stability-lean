import LengthGrowth.ActualFlow.JoinTest

/-! Transport a fixed-interval test to the growing interval with its
inverse Jacobian. A smooth positive extension of the length avoids any
differentiability requirement on the clamped length at time zero. -/

noncomputable section
open Filter Set Topology
namespace LengthGrowth.RotatingFront.Rows.Join.Test
set_option maxHeartbeats 800000

variable {R ω t : ℝ} (z : Test 1 0)

/-- The cutoff changes the affine expression only at negative times
when the velocity is nonnegative. -/
private def prolong (R ω t : ℝ) := R + ω*t * χ (-(ω*t))

private theorem prolong_pos (hR : 1 ≤ R) (ω t : ℝ) : 0 < prolong R ω t := by
  unfold prolong
  rcases le_total 0 (ω*t) with hp|hp
  · exact add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hR) (mul_nonneg hp (χ_nonneg _))
  rcases le_total (3/4:ℝ) (-(ω*t)) with h|h
  · rw [χ_zero h,mul_zero,add_zero]
    exact zero_lt_one.trans_le hR
  linarith [mul_le_mul_of_nonpos_left (χ_le_one (-(ω*t))) hp]

private theorem prolong_smooth (R ω : ℝ) : ContDiff ℝ 1 (prolong R ω) := by
  have hc := contDiff_infty.mp χ_smooth 1
  unfold prolong
  fun_prop

private theorem prolong_eq (R : ℝ) (hw : 0 ≤ ω) (ht : 0 ≤ t) :
    prolong R ω t = lengthAt R ω t := by
  rw [prolong,χ_one (by linarith [mul_nonneg hw ht]),mul_one,lengthAt,max_eq_left ht]

private theorem prolong_deriv (R : ℝ) (hw : 0 ≤ ω) (ht : 0 ≤ t) :
    HasDerivAt (prolong R ω) ω t := by
  have h : HasDerivAt (fun r => R + ω*r) ω t := by
    simpa using ((hasDerivAt_id' t).const_mul ω).const_add R
  refine h.congr_of_eventuallyEq ?_
  have hc : Continuous (fun r : ℝ => -(ω*r)) := by fun_prop
  filter_upwards [hc.continuousAt.eventually
    (gt_mem_nhds (by change -(ω*t) < 11/20; linarith [mul_nonneg hw ht]))] with r hr
  rw [prolong,χ_one (show -(ω*r) ≤ 11/20 from le_of_lt hr),mul_one]

private def chart (R ω : ℝ) (p : ℝ × ℝ) := (p.1,p.2/prolong R ω p.1)
private def jac (R ω : ℝ) (p : ℝ × ℝ) := ((1/prolong R ω p.1 : ℝ) : ℂ)

private theorem chart_smooth (hR : 1 ≤ R) (ω : ℝ) : ContDiff ℝ 1 (chart R ω) :=
  contDiff_fst.prodMk (contDiff_snd.div ((prolong_smooth R ω).comp contDiff_fst)
    (fun p => (prolong_pos hR ω p.1).ne'))

private theorem jac_smooth (hR : 1 ≤ R) (ω : ℝ) : ContDiff ℝ 1 (jac R ω) :=
  Complex.ofRealCLM.contDiff.comp
    (contDiff_const.div ((prolong_smooth R ω).comp contDiff_fst)
      (fun p => (prolong_pos hR ω p.1).ne'))

private theorem chart_off (hR : 1 ≤ R) (hw : 0 ≤ ω) (t x : ℝ)
    (h : t ≤ 0 ∨ z.M ≤ t ∨ x ≤ 0 ∨ lengthAt R ω t ≤ x) :
    z.f (chart R ω (t,x)) = 0 ∧ fderiv ℝ z.f (chart R ω (t,x)) = 0 := by
  apply z.off
  rcases h with ht|ht|hx|hx
  · exact Or.inl ht
  · exact Or.inr (.inl ht)
  · exact Or.inr (.inr (.inl (div_nonpos_of_nonpos_of_nonneg hx (prolong_pos hR ω t).le)))
  rcases le_total t 0 with ht|ht
  · exact Or.inl ht
  refine Or.inr (.inr (.inr ?_))
  change lengthAt 1 0 t ≤ x/prolong R ω t
  rw [lengthAt,zero_mul,add_zero,le_div_iff₀ (prolong_pos hR ω t),one_mul,prolong_eq R hw ht]
  exact hx

def rescale (hR : 1 ≤ R) (hw : 0 ≤ ω) : Test R ω where
  f := jac R ω * (z.f ∘ chart R ω)
  smooth := (jac_smooth hR ω).mul (z.smooth.comp (chart_smooth hR ω))
  M := z.M
  pos := z.pos
  off := by
    intro t x h
    obtain ⟨hv,hd⟩ := z.chart_off hR hw t x h
    have he : fderiv ℝ (z.f ∘ chart R ω) (t,x) = 0 := by
      rw [((z.smooth.differentiable one_ne_zero _).hasFDerivAt.comp (t,x)
        ((chart_smooth hR ω).differentiable one_ne_zero _).hasFDerivAt).fderiv,hd]
      simp
    rw [fderiv_mul ((jac_smooth hR ω).differentiable one_ne_zero _)
      ((z.smooth.comp (chart_smooth hR ω)).differentiable one_ne_zero _),he]
    simp [hv]
    ext <;> simp

theorem rescale_f (hR : 1 ≤ R) (hw : 0 ≤ ω) (ht : 0 ≤ t) (x : ℝ) :
    (z.rescale hR hw).f (t,x) =
      ((1 / lengthAt R ω t : ℝ) : ℂ) * z.f (t,x/lengthAt R ω t) := by
  simp only [rescale,Pi.mul_apply,Function.comp_apply,chart,jac,prolong_eq R hw ht]

private theorem along {u : ℝ → ℝ} {d : ℝ} (hu : HasDerivAt u d t) :
    HasDerivAt (fun r => z.f (r,u r)) (z.dt t (u t) + (d:ℂ)*z.dx t (u t)) t := by
  let T := fderiv ℝ z.f (t,u t)
  have he : T (1,d) = T (1,0) + (d:ℂ)*T (0,1) := by
    rw [show ((1,d) : ℝ × ℝ) = (1,0) + d • ((0,1) : ℝ × ℝ) by ext <;> simp,
      map_add,map_smul,Complex.real_smul]
  change HasDerivAt _ (T (1,0) + (d:ℂ)*T (0,1)) t
  rw [← he]
  exact (z.smooth.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk hu)

theorem rescale_dt (hR : 1 ≤ R) (hw : 0 ≤ ω) (ht : 0 ≤ t) (x : ℝ) :
    let L := lengthAt R ω t
    (z.rescale hR hw).dt t x = ((1/L : ℝ) : ℂ) * z.dt t (x/L) -
      ((ω/L^2 : ℝ) : ℂ) * (z.f (t,x/L) + ((x/L : ℝ) : ℂ) * z.dx t (x/L)) := by
  have hl := prolong_deriv R hw ht
  have hp := (prolong_pos hR ω t).ne'
  have dh := ((hasDerivAt_const t (1:ℝ)).div hl hp).ofReal_comp
  have du := z.along ((hasDerivAt_const t x).div hl hp)
  dsimp only
  apply ((z.rescale hR hw).dt_deriv t x).unique
  apply (dh.mul du).congr_deriv
  simp only [Pi.div_apply, prolong_eq R hw ht]
  push_cast
  simp only [div_eq_mul_inv]
  ring

#print axioms rescale
#print axioms rescale_f
#print axioms rescale_dt
end LengthGrowth.RotatingFront.Rows.Join.Test
