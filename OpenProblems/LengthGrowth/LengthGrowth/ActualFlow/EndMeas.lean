import LengthGrowth.ActualFlow.EndControl

/-! Joint measurability suffices for the length equation. In particular, no
regularity in time of the spatial derivative is required beyond measurability. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 850000

variable {L b : ℝ → ℝ} {u v w z : ℝ → ℝ → ℝ}

theorem endIntegral_meas (hl : Measurable L) (hu : Measurable (Function.uncurry u)) :
    Measurable (fun t => ∫ x in Ioc (0:ℝ) (L t), u t x) := by
  let S := {q : ℝ × ℝ | q.2 ∈ Ioc (0:ℝ) (L q.1)}
  have hs : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hl.comp measurable_fst))
  have hi : Measurable (fun t => ∫ x : ℝ, S.indicator (Function.uncurry u) (t,x)) :=
    (hu.indicator hs).stronglyMeasurable.integral_prod_right'.measurable
  have e (t : ℝ) : (fun x => S.indicator (Function.uncurry u) (t,x)) =
      (Ioc 0 (L t)).indicator (u t) := by
    funext x
    by_cases h : x ∈ Ioc 0 (L t)
    · rw [indicator_of_mem (show (t,x) ∈ S from h),indicator_of_mem h]
      rfl
    · rw [indicator_of_notMem (show (t,x) ∉ S from h),indicator_of_notMem h]
  simp_rw [e,integral_indicator measurableSet_Ioc] at hi
  exact hi

theorem endNorm_meas (hl : Measurable L) (hu : Measurable (Function.uncurry u)) :
    Measurable (fun t => endNorm (L t) (u t)) := by
  have hi := endIntegral_meas (u := fun t x => (u t x)^2) hl (hu.pow_const 2)
  exact Real.continuous_sqrt.measurable.comp hi

theorem endSize_meas (hl : Measurable L) (hu : Measurable (Function.uncurry u))
    (hv : Measurable (Function.uncurry v)) :
    Measurable (fun t => endSize (L t) (u t) (v t)) :=
  ((Real.continuous_sqrt.measurable.comp hl).add (endNorm_meas hl hv)).mul
    ((endNorm_meas hl hu).add (endNorm_meas hl hv))

theorem endDist_meas (hl : Measurable L) (hu : Measurable (Function.uncurry u))
    (hv : Measurable (Function.uncurry v)) (hw : Measurable (Function.uncurry w))
    (hz : Measurable (Function.uncurry z)) :
    Measurable (fun t => endDist (L t) (u t) (v t) (w t) (z t)) :=
  (((Real.continuous_sqrt.measurable.comp hl).add (endNorm_meas hl hv)).add
    (endNorm_meas hl hz)).mul
      ((endNorm_meas (u := fun t => u t - w t) hl (hu.sub hw)).add
        (endNorm_meas (u := fun t => v t - z t) hl (hv.sub hz)))

theorem endTermAt_meas (a : Profile) (hl : Continuous L) (hL : ∀ t, 2 ≤ L t)
    (hu : Measurable (Function.uncurry u)) (hv : Measurable (Function.uncurry v))
    (hc : Continuous b) (hb : ∀ t : ℝ, |b t| ≤ 1/2) :
    Measurable (Function.uncurry (fun t => endTermAt a (L t) (b t) (u t) (v t))) := by
  let m (t : ℝ) := stretch (L t) (b t)
  have cm : Continuous m :=
    continuous_const.add (hc.div hl (fun t => by linarith [hL t]))
  have mp : Continuous (fun q : ℝ × ℝ => m q.1) := cm.comp continuous_fst
  have cs : Continuous (fun q : ℝ × ℝ => (q.1,m q.1*q.2)) :=
    continuous_fst.prodMk (mp.mul continuous_snd)
  have hs : ∀ t : ℝ, 1 ≤ L t+b t := fun t => by linarith [hL t,(abs_le.mp (hb t)).1]
  have h₀ := truncated_jet_cont a (L := fun t => L t + b t) (hl.add hc) hs 0
  have h₁ := truncated_jet_cont a (L := fun t => L t + b t) (hl.add hc) hs 1
  simp only [iteratedDeriv_zero,iteratedDeriv_one] at h₀ h₁
  have hk := (h₀.comp cs).measurable
  have hp := (h₁.comp cs).measurable
  have hm := mp.measurable
  exact ((((measurable_const.mul hp).mul hv).sub
    (((measurable_const.mul hm).mul (hk.pow_const 3)).mul hu)).add
      ((hv.pow_const 2).div hm)).sub
        (hm.mul (((((measurable_const.mul (hk.pow_const 2)).mul (hu.pow_const 2)).add
          ((measurable_const.mul hk).mul (hu.pow_const 3)))).add
          ((hu.pow_const 4).div measurable_const)))

private def observedRate (a : Profile) (L b : ℝ) (u v : ℝ → ℝ) :=
  -(Quarter.G (truncated a (L+b)) (L+b) +
    ∫ x in Ioc (0:ℝ) L, endTermAt a L b u v x) - a.w

private theorem observedRate_eq (a : Profile) {r c : ℝ} {f g : ℝ → ℝ} (hr : 2 ≤ r)
    (hc : |c| ≤ 1/2) (hs : EndSlice r f g) :
    observedRate a r c f g = lengthRate a r c f := by
  have e := driftEnd_integral a hr hc hs.cont hs.mem hs.diff hs.right
  rw [intervalIntegral.integral_of_le (by linarith : (0:ℝ) ≤ r)] at e
  exact congrArg (fun q => -q - a.w) e.symm

private theorem diagonal_cont {f : ℝ → ℝ → ℝ} {k : ℝ → ℝ}
    (hf : Continuous (fun z : ℝ × ℝ => f z.1 z.2)) (hk : Continuous k) :
    Continuous (fun t => f t (k t)) :=
  hf.comp (continuous_id.prodMk hk)

private theorem endpoint_core_cont (a : Profile) {k : ℝ → ℝ} (hk : Continuous k)
    (hp : ∀ t, 1 ≤ k t) :
    Continuous (fun t => Quarter.G (truncated a (k t)) (k t)) :=
  diagonal_cont (f := fun t x => Quarter.G (truncated a (k t)) x)
    (truncated_G_cont a hk hp) hk

private theorem combine_meas {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Measurable g) (w : ℝ) :
    Measurable (fun t => -(f t + g t) - w) :=
  (hf.measurable.add hg).neg.sub measurable_const

private theorem observedRate_meas (a : Profile) (hl : Continuous L) (hL : ∀ t, 2 ≤ L t)
    (hu : Measurable (Function.uncurry u)) (hv : Measurable (Function.uncurry v))
    (hc : Continuous b) (hb : ∀ t : ℝ, |b t| ≤ 1/2) :
    Measurable (fun t => observedRate a (L t) (b t) (u t) (v t)) := by
  have hp : ∀ t : ℝ, 1 ≤ L t+b t := fun t => by linarith [hL t,(abs_le.mp (hb t)).1]
  have hg := endpoint_core_cont a (k := fun t => L t+b t) (hl.add hc) hp
  let f (t : ℝ) := endTermAt a (L t) (b t) (u t) (v t)
  have hf : Measurable (Function.uncurry f) := endTermAt_meas a hl hL hu hv hc hb
  have hi := endIntegral_meas (L := L) (u := f) hl.measurable hf
  unfold observedRate
  exact combine_meas hg hi a.w

theorem end_meas (a : Profile) (hl : Continuous L) (hL : ∀ t, 2 ≤ L t)
    (hu : Measurable (Function.uncurry u)) (hv : Measurable (Function.uncurry v))
    (hs : ∀ᵐ t ∂half, EndSlice (L t) (u t) (v t))
    (hc : Continuous b) (hb : ∀ t : ℝ, |b t| ≤ 1/2) :
    AEStronglyMeasurable (fun t => lengthRate a (L t) (b t) (u t)) half :=
  (observedRate_meas a hl hL hu hv hc hb).aestronglyMeasurable.congr
    (hs.mono fun t ht => observedRate_eq a (hL t) (hb t) ht)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.endNorm_meas
#print axioms LengthGrowth.RotatingFront.Rows.Join.endSize_meas
#print axioms LengthGrowth.RotatingFront.Rows.Join.endDist_meas
#print axioms LengthGrowth.RotatingFront.Rows.Join.end_meas
