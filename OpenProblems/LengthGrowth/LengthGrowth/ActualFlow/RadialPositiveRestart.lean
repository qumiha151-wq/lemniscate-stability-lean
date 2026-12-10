import LengthGrowth.ActualFlow.RadialSmoothEvolution
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
open Set Filter
open scoped ContDiff Topology
open LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.RadialWiener.Coefficients

private def positiveClock (s:ℝ):=1+s*Real.smoothTransition (4*s+2)

private theorem positiveClock_smooth:ContDiff ℝ ∞ positiveClock :=
  contDiff_const.add (contDiff_id.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const)))

private theorem positiveClock_pos (s:ℝ):0<positiveClock s:=by
  unfold positiveClock
  by_cases z:s≤-(1/2:ℝ)
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 4*s+2≤0),mul_zero,add_zero];norm_num
  by_cases n:0≤s
  · linarith [mul_nonneg n (Real.smoothTransition.nonneg (4*s+2))]
  · linarith [mul_le_mul_of_nonpos_left (Real.smoothTransition.le_one (4*s+2)) (le_of_not_ge n)]

private theorem positiveClock_shift {s:ℝ} (hs:0≤s):positiveClock s=1+s:=by
  unfold positiveClock
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1≤4*s+2),mul_one]

/-- A positive-time smooth scalar radial solution can be restarted at native
time one. Smoothness at negative or zero original time is unnecessary. -/
theorem positive_time_length {m K:ℝ} (hm:0<m) (h:ℝ→ℝ→ℝ)
    (sh:ContDiffOn ℝ ∞ (Function.uncurry h) ((Ioi 0) ×ˢ (univ:Set ℝ)))
    (per:∀s,0<s→Function.Periodic (h s) period) (pos:∀s,0<s→∀x,0<1+h s x)
    (pde:∀s,0<s→∀x∈Icc 0 period,HasDerivAt (fun u=>h u x)
      (radialRhs (realJet m (h s) 0 x) (realJet m (h s) 1 x) (realJet m (h s) 2 x)
        (realJet m (h s) 3 x) (realJet m (h s) 4 x)) s)
    (small:moment m 1 (complexify (h 1))<basinRadius)
    (R τ:ℝ→ℝ) (radius:∀t,0<R t) (scale:∀t,0<t→(R t)^4=K+2*t) (clock:Tendsto τ atTop atTop) :
    Tendsto (fun t=>materialLength (scalePosition (R t) (polarPosition (fun y=>1+h (τ t) (y/m))))
      (period*m)^4/t) atTop (𝓝 (2*(period*m)^4)) := by
  let f:=fun s=>h (positiveClock s)
  have sf:ContDiff ℝ ∞ (fun z:ℝ×ℝ=>f z.1 z.2) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    have c:ContDiffAt ℝ ∞ (Function.uncurry h) (positiveClock z.1,z.2):=
      sh.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨positiveClock_pos z.1,mem_univ z.2⟩)
    exact c.comp z (((positiveClock_smooth.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)
  have ini:moment m 1 (complexify (f 0))<basinRadius:=by
    simpa only [f,positiveClock_shift le_rfl,add_zero] using small
  have ode s (hs:0<s) x (hx:x∈Icc 0 period) : HasDerivAt (fun v=>f v x)
      (radialRhs (realJet m (f s) 0 x) (realJet m (f s) 1 x) (realJet m (f s) 2 x)
        (realJet m (f s) 3 x) (realJet m (f s) 4 x)) s := by
    have timeDeriv:=((pde (1+s) (by linarith) x hx).comp s ((hasDerivAt_id s).const_add 1))
    have ev:(fun v=>f v x)=ᶠ[𝓝 s] ((fun u=>h u x) ∘ fun v=>1+v) := by
      filter_upwards [Ioi_mem_nhds hs] with v hv
      simp only [f,positiveClock_shift hv.le,Function.comp_apply]
    simpa only [f,positiveClock_shift hs.le,id_eq,mul_one] using timeDeriv.congr_of_eventuallyEq ev
  have result:=smooth_radial_length hm f sf (fun s=>per _ (positiveClock_pos s))
    (fun s=>pos _ (positiveClock_pos s)) ode ini R (fun t=>τ t-1) radius scale
    (by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1:ℝ) clock)
  apply result.congr'
  filter_upwards [clock.eventually (eventually_ge_atTop (1:ℝ))] with t ht
  simp only [f,positiveClock_shift (sub_nonneg.mpr ht),show 1+(τ t-1)=τ t by ring]

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.positive_time_length
