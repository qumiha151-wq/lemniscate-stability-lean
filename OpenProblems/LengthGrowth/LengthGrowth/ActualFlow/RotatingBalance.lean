import LengthGrowth.ActualFlow.PhaseSplit

noncomputable section
open Filter Topology
namespace LengthGrowth.RotatingFront

def excess (k F : ℝ) : ℝ := F^2-k*F/2-(k^2-1)/4
def flux (w k p F G : ℝ) : ℝ := p*F+(1-k^2)*G/2-w*k

structure Profile where
  k : ℝ → ℝ
  p : ℝ → ℝ
  F : ℝ → ℝ
  G : ℝ → ℝ
  w : ℝ
  dk : ∀ s, HasDerivAt k (p s) s
  dp : ∀ s, HasDerivAt p (F s-k s^3/2) s
  dF : ∀ s, HasDerivAt F (k s*G s+w) s
  dG : ∀ s, HasDerivAt G (1/2-k s*F s) s

namespace Profile
variable (a : Profile)

theorem flux_deriv (s : ℝ) :
    HasDerivAt (fun x => flux a.w (a.k x) (a.p x) (a.F x) (a.G x))
      (excess (a.k s) (a.F s)) s := by
  apply ((((a.dp s).mul (a.dF s)).add
    (((((a.dk s).pow 2).const_sub 1).mul (a.dG s)).div_const 2)).sub
      ((a.dk s).const_mul a.w)).congr_deriv
  unfold excess
  simp only [Pi.pow_apply]
  ring

theorem balance {u v : ℝ} (h : u ≤ v) :
    (∫ x in u..v, excess (a.k x) (a.F x)) =
    flux a.w (a.k v) (a.p v) (a.F v) (a.G v) -
    flux a.w (a.k u) (a.p u) (a.F u) (a.G u) := by
  have ck : Continuous a.k := continuous_iff_continuousAt.mpr fun x => (a.dk x).continuousAt
  have cf : Continuous a.F := continuous_iff_continuousAt.mpr fun x => (a.dF x).continuousAt
  have ce : Continuous (fun x => excess (a.k x) (a.F x)) := by
    unfold excess
    fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun x => flux a.w (a.k x) (a.p x) (a.F x) (a.G x))
    h (fun x _ => (a.flux_deriv x).continuousAt.continuousWithinAt)
    (fun x _ => a.flux_deriv x) (ce.intervalIntegrable ..)

/-- Only the limits of the four coordinates are needed. The primitive
also applies when the convergence is slower than exponential. -/
theorem half_line (k0 : a.k 0 = 0) (f0 : a.F 0 = 0) (g0 : a.G 0 = 0)
    (hk : Tendsto a.k atTop (𝓝 1)) (hp : Tendsto a.p atTop (𝓝 0))
    (hf : Tendsto a.F atTop (𝓝 (1/2))) (hg : Tendsto a.G atTop (𝓝 (-a.w))) :
    Tendsto (fun v => ∫ x in (0:ℝ)..v, excess (a.k x) (a.F x)) atTop (𝓝 (-a.w)) := by
  have h : Tendsto (fun x => flux a.w (a.k x) (a.p x) (a.F x) (a.G x)) atTop
      (𝓝 (flux a.w 1 0 (1/2) (-a.w))) :=
    ((hp.mul hf).add (((tendsto_const_nhds.sub (hk.pow 2)).mul hg).div_const 2)).sub
      (tendsto_const_nhds.mul hk)
  have h' : flux a.w 1 0 (1/2) (-a.w) = -a.w := by unfold flux; ring
  rw [h'] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [a.balance hx,k0,f0,g0]
  unfold flux
  ring

end Profile
end LengthGrowth.RotatingFront
#print axioms LengthGrowth.RotatingFront.Profile.half_line
