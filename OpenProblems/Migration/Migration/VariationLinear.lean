import Migration.ContinuationGlobal

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


private theorem path_add {h : ℝ} (hh : 0<h) (n : ℝ) (a b : Path h) :
    pathMode hh.le n (a+b)=pathMode hh.le n a+pathMode hh.le n b := by
  apply ContinuousMap.ext
  intro t
  let g := fun (f:Path h) (s:ℝ) => (Real.exp ((s-(t:ℝ))*n^4):ℂ)*IccExtend hh.le f s
  have cg (f : Path h) : Continuous (g f) :=
    (Complex.continuous_ofReal.comp (by fun_prop)).mul (continuous_IccExtend_iff.mpr f.continuous)
  change _ = (∫ s in (0:ℝ)..t,g a s)+(∫ s in (0:ℝ)..t,g b s)
  rw [←intervalIntegral.integral_add ((cg _).intervalIntegrable ..) ((cg _).intervalIntegrable ..)]
  apply intervalIntegral.integral_congr
  intro s _
  exact mul_add (Real.exp ((s-(t:ℝ))*n^4):ℂ) (IccExtend hh.le a s) (IccExtend hh.le b s)

private theorem path_scale {h : ℝ} (hh : 0<h) (n : ℝ) (r : ℝ) (a : Path h) :
    pathMode hh.le n (r • a)=r • pathMode hh.le n a := by
  apply ContinuousMap.ext
  intro t
  change _ = r • (∫ s in (0:ℝ)..t, (Real.exp ((s-(t:ℝ))*n^4):ℂ)*IccExtend hh.le a s)
  rw [←intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro s _
  exact mul_smul_comm r (Real.exp ((s-(t:ℝ))*n^4):ℂ) (IccExtend hh.le a s)

def liftLinear {h : ℝ} (hh : 0<h) : Spectrum h →L[ℝ] Spectrum h := by
  let L : Spectrum h →ₗ[ℝ] Spectrum h := {
    toFun := lift hh
    map_add' := by
      intro x y
      apply Subtype.ext;funext n
      change (1+(n:ℝ)^2:ℝ) • pathMode hh.le n (x n+y n) =
        (1+(n:ℝ)^2:ℝ) • pathMode hh.le n (x n) + (1+(n:ℝ)^2:ℝ) • pathMode hh.le n (y n)
      rw [path_add hh]
      exact smul_add (1+(n:ℝ)^2:ℝ) (pathMode hh.le n (x n)) (pathMode hh.le n (y n))
    map_smul' := by
      intro r x
      apply Subtype.ext;funext n
      change (1+(n:ℝ)^2:ℝ) • pathMode hh.le n (r • x n) =
        r • (1+(n:ℝ)^2:ℝ) • pathMode hh.le n (x n)
      rw [path_scale hh,smul_comm] }
  exact L.mkContinuous (h+Real.sqrt h) (lift_bound hh)

def heatLinear (h : ℝ) : Data →L[ℝ] Spectrum h := by
  let L : Data →ₗ[ℝ] Spectrum h := {
    toFun := heat h
    map_add' := by
      intro x y
      apply Subtype.ext;funext n
      apply ContinuousMap.ext;intro t
      exact mul_add (Real.exp (-(t:ℝ)*(n:ℝ)^4):ℂ) (x n) (y n)
    map_smul' := by
      intro r x
      apply Subtype.ext;funext n
      apply ContinuousMap.ext;intro t
      exact mul_smul_comm r (Real.exp (-(t:ℝ)*(n:ℝ)^4):ℂ) (x n) }
  exact L.mkContinuous 1 (fun d => by rw [one_mul]; exact heat_norm h d)

theorem heat_smooth (h : ℝ) : ContDiff ℝ ∞ (heat h) := (heatLinear h).contDiff
theorem lift_smooth {h : ℝ} (hh : 0<h) : ContDiff ℝ ∞ (lift hh) := (liftLinear hh).contDiff

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.heat_smooth
#print axioms MigrationGeometry.RestartDuhamel.lift_smooth
