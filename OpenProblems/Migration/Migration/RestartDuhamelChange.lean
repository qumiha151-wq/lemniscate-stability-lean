import Migration.RestartDuhamel

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel

private theorem path_sub {h : ℝ} (hh : 0<h) (n : ℝ) (a b : Path h) :
    pathMode hh.le n a - pathMode hh.le n b = pathMode hh.le n (a-b) := by
    apply ContinuousMap.ext;intro t
    change mode n (IccExtend hh.le a) t - mode n (IccExtend hh.le b) t =
      mode n (IccExtend hh.le (a-b:Path h)) t
    let g := fun (f:Path h) (s:ℝ)=>(Real.exp ((s-(t:ℝ))*(n:ℝ)^4):ℂ)*IccExtend hh.le f s
    have cg (f : Path h) : Continuous (g f) :=
      (Complex.continuous_ofReal.comp (by fun_prop)).mul (continuous_IccExtend_iff.mpr f.continuous)
    change (∫ s in (0:ℝ)..t,g a s)-(∫ s in (0:ℝ)..t,g b s)=_
    rw [←intervalIntegral.integral_sub ((cg _).intervalIntegrable ..) ((cg _).intervalIntegrable ..)]
    apply intervalIntegral.integral_congr; intro s _
    exact (mul_sub (Real.exp ((s-(t:ℝ))*n^4):ℂ)
      (IccExtend hh.le a s) (IccExtend hh.le b s)).symm

theorem lift_change {h : ℝ} (hh : 0<h) (a b : Spectrum h) :
    ‖lift hh a-lift hh b‖≤(h+Real.sqrt h)*‖a-b‖ := by
  have e : lift hh a-lift hh b=lift hh (a-b) := by
    apply Subtype.ext;funext n
    exact ((smul_sub (1+(n:ℝ)^2) (pathMode hh.le n (a n)) (pathMode hh.le n (b n))).symm).trans
      (congrArg (fun z : Path h => (1+(n:ℝ)^2) • z) (path_sub hh n (a n) (b n)))
  rw [e];exact lift_bound .. 

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.lift_change
