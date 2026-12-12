import LengthGrowth.ActualFlow.RealPlaneBounds
import LengthGrowth.ActualFlow.TailSplit

/-! Action estimate for the actual oscillator of the infinite-tail project. -/
noncomputable section
open Real Set MeasureTheory
namespace LengthGrowth.RotatingFront.RealPlanes

open Tail

theorem oscillator (d : Block) (y : V2) {R : ℝ}
    (hh : |-d.a| ≤ 3/10) (hv : 13/10 ≤ d.v)
    (hb : |d.w-2*(-d.a)*d.v| ≤ 9/10)
    (hc : 0 ≤ 3/2-d.v+4*(-d.a)^2) (hc' : 3/2-d.v+4*(-d.a)^2 ≤ 11/20)
    (hs : (-d.a)*(d.w-2*(-d.a)*d.v) ≤ 0)
    (hk : |y 0| ≤ 8/5*R) (hp : |y 1| ≤ 8/5*R) (t : ℝ) :
    ‖d.incl (d.wave t y)‖ ≤ 3*exp (-d.a*t)*R := by
  let k := fun s => d.wave s y 0
  let p := fun s => d.wave s y 1
  have hd (i : Fin 2) (s : ℝ) :
      HasDerivAt (fun z => d.wave z y i)
        ((d.gen (d.wave s y) - d.a • (d.wave s y)) i) s := by
    have h := (d.wave_deriv s).clm_apply (hasDerivAt_const s y)
    apply ((hasDerivAt_const s (at2 i)).clm_apply h).congr_deriv
    simp
  have dk : ∀ s, HasDerivAt k (p s) s := by
    intro s
    apply (hd 0 s).congr_deriv
    simp [Block.gen,J,p]
  have dp : ∀ s, HasDerivAt p (-d.v*k s+2*(-d.a)*p s) s := by
    intro s
    apply (hd 1 s).congr_deriv
    simp [Block.gen,J,k,p]
    ring
  have hk0 : |k 0| ≤ 8/5*R := by simpa [k,d.wave_zero] using hk
  have hp0 : |p 0| ≤ 8/5*R := by simpa [p,d.wave_zero] using hp
  obtain ⟨h1,h2,h3,h4⟩ := four_bounds dk dp hh hv d.hi hk0 hp0 hb hc hc' hs t
  apply le4 h1 h2
  · simpa [Block.incl,includePlane,sheet,k,p,sub_eq_add_neg] using h3
  · simpa [Block.incl,includePlane,sheet,k,p,sub_eq_add_neg] using h4

end LengthGrowth.RotatingFront.RealPlanes
