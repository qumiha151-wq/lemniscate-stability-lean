import LengthGrowth.ActualFlow.RadialActualForcing
import LengthGrowth.ActualFlow.RadialFieldLength
import LengthGrowth.ActualFlow.FamilyRegularity

noncomputable section
open Set Filter Topology
open scoped ContDiff
open LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.RadialWiener.Coefficients

private theorem smooth_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → ℝ → E} (sh : ContDiff ℝ ∞ (fun z:ℝ×ℝ=>h z.1 z.2)) (j:ℕ) :
    ContDiff ℝ ∞ (fun z:ℝ×ℝ=>iteratedDeriv j (h z.1) z.2) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using sh
  | succ j ih =>
    have d := joint_smooth_deriv_space (I:=univ) isOpen_univ (f:=fun t => iteratedDeriv j (h t)) ih.contDiffOn
    simpa only [iteratedDeriv_succ,univ_prod_univ,contDiffOn_univ] using d

theorem smooth_actual_spacetime (m : ℝ) {h : ℝ → ℝ → ℝ} (sh : ContDiff ℝ ∞ (fun z:ℝ×ℝ=>h z.1 z.2))
    (pos : ∀t x,0<1+h t x) :
    ContDiff ℝ ∞ (fun z : ℝ×ℝ => actualForcing m (h z.1) z.2) := by
  let J := fun (j:ℕ) (z:ℝ×ℝ) => realJet m (h z.1) j z.2
  have sj (j : ℕ) : ContDiff ℝ ∞ (J j) := contDiff_const.mul (smooth_jets sh j)
  have p (z : ℝ×ℝ) : 0<1+J 0 z := by simpa [J,realJet] using pos z.1 z.2
  have W (z : ℝ×ℝ) : 0<speedSq (1+J 0 z) (J 1 z) := by unfold speedSq;nlinarith [sq_pos_of_pos (p z),sq_nonneg (J 1 z)]
  have num : ContDiff ℝ ∞ (fun z=>forceNum (1+J 0 z) (J 1 z) (J 2 z) (J 3 z) (J 4 z)) := by
    unfold forceNum curvatureNum curvatureNum₁ curvatureNum₂ speedSq speedSq₁ speedSq₂;fun_prop
  have den : ContDiff ℝ ∞ (fun z=>2*(1+J 0 z)*(speedSq (1+J 0 z) (J 1 z))^4) := by unfold speedSq;fun_prop
  have quotient := num.div den (fun z=>mul_ne_zero (mul_ne_zero (by norm_num) (p z).ne') (pow_ne_zero _ (W z).ne'))
  exact (quotient.sub ((contDiff_const.add (sj 0)).div_const 2)).sub
    ((((sj 4).neg.sub (contDiff_const.mul (sj 2))).sub (contDiff_const.mul (sj 0))))

theorem projected_rhs_real (m : ℝ) (h : ℝ → ℝ) (sh : ContDiff ℝ ∞ h) (x : ℝ) :
    radialTimeRhs m (complexify (actualForcing m h)) (complexify h) x =
      (radialRhs (realJet m h 0 x) (realJet m h 1 x) (realJet m h 2 x) (realJet m h 3 x) (realJet m h 4 x) : ℂ) := by
  unfold radialTimeRhs
  simp only [iterated_complexify h sh,complexify,actualForcing,realJet,iteratedDeriv_zero,pow_zero,one_mul,Complex.real_smul]
  push_cast
  ring

/-- A global smooth positive polar solution to the actual fourth-order
radial equation, started with the explicit slope bound, has the sharp
physical length asymptotic. All nonlinear and spectral estimates are derived. -/
theorem smooth_radial_length {m K : ℝ} (hm : 0<m) (h : ℝ → ℝ → ℝ)
    (sh : ContDiff ℝ ∞ (fun z:ℝ×ℝ=>h z.1 z.2)) (per : ∀t,Function.Periodic (h t) period)
    (pos : ∀t x,0<1+h t x)
    (pde : ∀ t,0<t → ∀x∈Icc 0 period,HasDerivAt (fun s=>h s x)
      (radialRhs (realJet m (h t) 0 x) (realJet m (h t) 1 x) (realJet m (h t) 2 x)
        (realJet m (h t) 3 x) (realJet m (h t) 4 x)) t)
    (initial : moment m 1 (complexify (h 0))<basinRadius) (R τ : ℝ → ℝ) (radius : ∀t,0<R t)
    (scale : ∀ t,0<t →(R t)^4=K+2*t) (clock : Tendsto τ atTop atTop) :
    Tendsto (fun t=>materialLength (scalePosition (R t)
      (polarPosition (fun y=>1+h (τ t) (y/m)))) (period*m)^4/t) atTop (𝓝 (2*(period*m)^4)) := by
  let H := fun t => complexify (h t)
  let N := fun t => complexify (actualForcing m (h t))
  have Sh : ContDiff ℝ ∞ (fun z:ℝ×ℝ=>H z.1 z.2) := Complex.ofRealCLM.contDiff.comp sh
  have Sn : ContDiff ℝ ∞ (fun z:ℝ×ℝ=>N z.1 z.2) := Complex.ofRealCLM.contDiff.comp (smooth_actual_spacetime m sh pos)
  have slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → ℝ → E}
      (sg : ContDiff ℝ ∞ (fun z:ℝ×ℝ=>g z.1 z.2)) (t : ℝ) : ContDiff ℝ ∞ (g t) :=
    sg.comp (contDiff_const.prodMk contDiff_id)
  have ph (t) : Function.Periodic (H t) period := fun x=>congrArg Complex.ofReal (per t x)
  have pn (t) : Function.Periodic (N t) period := fun x=>congrArg Complex.ofReal (actual_forcing_periodic m (per t) x)
  have regs {C : ℝ → ℝ → ℂ} (s : ContDiff ℝ ∞ (fun z:ℝ×ℝ=>C z.1 z.2))
      (p : ∀t,Function.Periodic (C t) period) (j:ℕ) := smooth_spectral_regularity hm j C s.continuous
        (slice s) p (smooth_jets s (j+2)).continuous
  have actual (t x) := projected_rhs_real m (h t) (slice sh t) x
  have rhs : Continuous (fun z:ℝ×ℝ=>radialTimeRhs m (N z.1) (H z.1) z.2) := by
    unfold radialTimeRhs
    exact ((Sn.continuous.sub ((smooth_jets Sh 4).continuous.const_smul ((1/m)^4:ℝ))).sub
      ((smooth_jets Sh 2).continuous.const_smul ((5/2:ℝ)*(1/m)^2))).sub (Sh.continuous.const_smul (2:ℝ))
  have eqn (t : ℝ) (ht : 0<t) (x : ℝ) (hx : x∈Icc 0 period) :
      HasDerivAt (fun s=>H s x) (radialTimeRhs m (N t) (H t) x) t := by
    rw [actual t x]
    exact (pde t ht x hx).ofReal_comp
  have nonlinear (t : ℝ) (_ : 0<t) (small : seriesMass (fun i=>weight (coverFreq m i)) (coefficients H) t<basinRadius) :
      seriesMass (fun i=>weight (coverFreq m i)) (coefficients N) t ≤
        seriesMass (fun i=>weight (coverFreq m i)^5) (coefficients H) t/512 := by
    simpa only [moment,pow_one,seriesMass,coefficients,H,N] using
      actual_force_small hm (h t) (slice sh t) (per t) (by simpa only [moment,pow_one,H,coefficients,seriesMass] using small.le)
  have hr : RegularSeries (fun n=>weight (coverFreq m n)^1) (coefficients H) := regs Sh ph 1
  have nr : RegularSeries (fun n=>weight (coverFreq m n)^1) (coefficients N) := regs Sn pn 1
  simp only [pow_one] at hr nr
  exact field_length_limit hm H N Sh.continuous.continuousOn rhs.continuousOn (fun t _=>(slice Sn t).continuous)
    (fun t _=>ph t) (fun t _=>slice Sh t) eqn hr (regs Sh ph 5) nr
    (by simpa only [moment,pow_one,H,coefficients,seriesMass] using initial) nonlinear R τ radius scale clock

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.smooth_radial_length
