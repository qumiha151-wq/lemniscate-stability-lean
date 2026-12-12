import Migration.QuarterCoordinates
import Migration.RestartWindowFixed

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.Quarter

private theorem mode_add (n a t : ℝ) (F : ℝ → ℂ) (cf : Continuous F) :
    mode n F (a+t)=(Real.exp (-t*n^4):ℂ)*mode n F a+mode n (fun s => F (a+s)) t := by
  let G := fun s : ℝ => (Real.exp ((s-(a+t))*n^4):ℂ)*F s
  have cg : Continuous G := (Complex.continuous_ofReal.comp (by fun_prop)).mul cf
  have left : (∫ s in 0..a,G s)=(Real.exp (-t*n^4):ℂ)*mode n F a := by
    rw [mode,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [G]
    rw [show (s-(a+t))*n^4=(-t*n^4)+(s-a)*n^4 from by ring,Real.exp_add,Complex.ofReal_mul,mul_assoc]
  have right : (∫ s in a..a+t,G s)=mode n (fun s => F (a+s)) t := by
    have tr := intervalIntegral.integral_comp_add_left (a:=(0:ℝ)) (b:=t) G a
    rw [add_zero] at tr
    rw [←tr,mode]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [G]
    rw [show a+s-(a+t)=s-t from by ring]
  change (∫ s in 0..a+t,G s)=_
  rw [←intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable 0 a)
    (cg.intervalIntegrable a (a+t)),left,right]

private def advance (n : ℝ) (d : ℂ) (F : ℝ → ℂ) (t : ℝ) :=
  (Real.exp (-t*n^4):ℂ)*d+(1+n^2) • mode n F t

private theorem advance_add (n a t : ℝ) (d : ℂ) (F : ℝ → ℂ) (cf : Continuous F) :
    advance n d F (a+t)=advance n (advance n d F a) (fun s => F (a+s)) t := by
  simp only [advance,mode_add n a t F cf,Complex.real_smul]
  rw [show -(a+t)*n^4=-t*n^4+-a*n^4 from by ring,Real.exp_add,Complex.ofReal_mul]
  ring

/-- Restarting a Picard iterate at its actual value has exactly the same
nonlinear forcing as applying Picard to its input restricted to the window. -/
theorem window_iterate {H a b : ℝ} (ha : 0≤a) (hb : 0<b) (ab : a+b≤H) (hH : 0<H)
    (d : Data) (x : Spectrum H) :
    windowSpectrum ha ab (picard hH d x)=
      picard hb (slice (picard hH d x) ⟨a,ha,by linarith⟩) (windowSpectrum ha ab x) := by
  apply Subtype.ext
  funext n
  apply ContinuousMap.ext
  intro t
  let F := IccExtend hH.le (angleRhs x n)
  have cf : Continuous F := continuous_IccExtend_iff.mpr (angleRhs x n).continuous
  let W := IccExtend hb.le (angleRhs (windowSpectrum ha ab x) n)
  have same (s : ℝ) (hs : s∈Icc 0 b) : W s=F (a+s) := by
    dsimp only [W,F]
    rw [←window_rhs]
    exact window_value ha ab hb.le hH.le _ n hs
  change advance (n:ℝ) (d n) F (a+t.val)=advance (n:ℝ) (advance (n:ℝ) (d n) F a) W t.val
  rw [advance_add _ _ _ _ _ cf]
  unfold advance
  congr 2
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.property.1] at hs
  dsimp only
  rw [same s ⟨hs.1,hs.2.trans t.property.2⟩]

end MigrationGeometry.RestartDuhamel.Quarter
#print axioms MigrationGeometry.RestartDuhamel.Quarter.window_iterate
