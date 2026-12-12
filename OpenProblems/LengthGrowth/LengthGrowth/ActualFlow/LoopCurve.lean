import LengthGrowth.ActualFlow.ArcExpand

/-! A continuous periodic angle whose sine and cosine have zero mean
determines a closed C¹ plane immersion parametrized by arclength. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join

def loopPoint (g : ℝ → ℝ) (x : ℝ) : ℂ :=
  (↑(∫ t in (0:ℝ)..x, Real.cos (g t)) : ℂ) + Complex.I * ↑(∫ t in (0:ℝ)..x, Real.sin (g t))

def loopTangent (g : ℝ → ℝ) (x : ℝ) : ℂ :=
  (Real.cos (g x) : ℂ) + Complex.I * (Real.sin (g x) : ℂ)

private theorem primitive_periodic {T : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f T) (hz : (∫ t in (0:ℝ)..T, f t) = 0) (x : ℝ) :
    (∫ t in (0:ℝ)..x+T, f t) = ∫ t in (0:ℝ)..x, f t := by
  have h := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := x) f T
  simp only [zero_add, hp _] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 T)
    (hf.intervalIntegrable T (x+T)), hz, zero_add, h]

theorem loop_periodic {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g T)
    (hc : (∫ x in (0:ℝ)..T, Real.cos (g x)) = 0)
    (hs : (∫ x in (0:ℝ)..T, Real.sin (g x)) = 0) :
    Function.Periodic (loopPoint g) T := by
  intro x
  have cc : Continuous (fun t => Real.cos (g t)) := Real.continuous_cos.comp hg
  have cs : Continuous (fun t => Real.sin (g t)) := Real.continuous_sin.comp hg
  rw [loopPoint, loopPoint,
    primitive_periodic cc (fun t => congrArg Real.cos (hp t)) hc x,
    primitive_periodic cs (fun t => congrArg Real.sin (hp t)) hs x]

theorem loop_deriv {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (loopPoint g) (loopTangent g x) x := by
  have cc : Continuous (fun t => Real.cos (g t)) := Real.continuous_cos.comp hg
  have cs : Continuous (fun t => Real.sin (g t)) := Real.continuous_sin.comp hg
  have dc := intervalIntegral.integral_hasDerivAt_right (cc.intervalIntegrable 0 x)
    (cc.stronglyMeasurableAtFilter _ _) cc.continuousAt
  have ds := intervalIntegral.integral_hasDerivAt_right (cs.intervalIntegrable 0 x)
    (cs.stronglyMeasurableAtFilter _ _) cs.continuousAt
  exact dc.ofReal_comp.add (ds.ofReal_comp.const_mul Complex.I)

theorem loop_unit (g : ℝ → ℝ) (x : ℝ) : ‖loopTangent g x‖ = 1 := by
  rw [loopTangent, mul_comm Complex.I, Complex.ofReal_cos, Complex.ofReal_sin,
    ← Complex.exp_mul_I]
  exact Complex.norm_exp_ofReal_mul_I _

theorem loop_smooth {g : ℝ → ℝ} (hg : Continuous g) : ContDiff ℝ 1 (loopPoint g) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (loop_deriv hg x).differentiableAt, ?_⟩
  rw [show deriv (loopPoint g) = loopTangent g from funext fun x => (loop_deriv hg x).deriv]
  unfold loopTangent
  fun_prop

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.loop_periodic
#print axioms LengthGrowth.RotatingFront.Rows.Join.loop_deriv
#print axioms LengthGrowth.RotatingFront.Rows.Join.loop_unit
#print axioms LengthGrowth.RotatingFront.Rows.Join.loop_smooth

