import Migration.LocalWords
import Migration.LocalFourier

noncomputable section
open MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate
open PhysicalModes GeometricRate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def dx (p : Series) : Series :=
  p.map fun z => (z.1,z.2.1,(z.2.1:ℂ)*Complex.I*z.2.2)

def dy (p : Series) : Series :=
  p.map fun z => (z.1-1,z.2.1,(z.1:ℂ)*z.2.2)

def prim (p : Series) : Series :=
  p.map fun z => (z.1,z.2.1,z.2.2 / ((z.2.1:ℂ)*Complex.I))

theorem val_dx (p : Series) (y x : ℝ) : HasDerivAt (val p y) (val (dx p) y x) x := by
  induction p with
  | nil =>
    rw [funext (val_nil y),show dx [] = [] by rfl,val_nil]
    exact hasDerivAt_const x (0:ℂ)
  | cons z p ih =>
    have h : HasDerivAt (fun u => z.2.2 * (y:ℂ)^z.1 * direction ((z.2.1:ℝ)*u))
        ((z.2.1:ℂ)*Complex.I*z.2.2 * (y:ℂ)^z.1 * direction ((z.2.1:ℝ)*x)) x := by
      apply ((Field.wave_hasDerivAt z.2.1 x).const_mul (z.2.2 * (y:ℂ)^z.1)).congr_deriv
      change _ = (z.2.1:ℂ)*Complex.I*z.2.2 * (y:ℂ)^z.1 * Field.wave z.2.1 x
      ring
    rw [funext (val_cons z p y),dx,List.map_cons,val_cons]
    exact h.add ih

theorem val_dy (p : Series) (y x : ℝ) :
    HasDerivAt (fun s => val p s x) (val (dy p) y x) y := by
  induction p with
  | nil =>
    simp only [dy,List.map_nil,val_nil]
    exact hasDerivAt_const y (0:ℂ)
  | cons z p ih =>
    have h : HasDerivAt (fun s : ℝ => z.2.2 * (s:ℂ)^z.1 * direction ((z.2.1:ℝ)*x))
        ((z.1:ℂ)*z.2.2 * (y:ℂ)^(z.1-1) * direction ((z.2.1:ℝ)*x)) y := by
      apply ((((hasDerivAt_id' y).ofReal_comp.pow z.1).const_mul z.2.2).mul_const
        (direction ((z.2.1:ℝ)*x))).congr_deriv
      rw [Complex.ofReal_one]
      ring
    simp only [dy,List.map_cons,val_cons]
    exact h.add ih

theorem val_x_cont (p : Series) (y : ℝ) : Continuous (val p y) :=
  continuous_iff_continuousAt.mpr fun x => (val_dx p y x).continuousAt

private theorem avg_sum {f g : ℝ → ℂ} (cf : Continuous f) (cg : Continuous g) :
    average (fun x => (f x + g x).re) =
      average (fun x => (f x).re) + average (fun x => (g x).re) := by
  simp only [average,Complex.add_re]
  have h : Continuous (fun x => (f x).re) := Complex.continuous_re.comp cf
  have k : Continuous (fun x => (g x).re) := Complex.continuous_re.comp cg
  rw [intervalIntegral.integral_add (h.intervalIntegrable ..) (k.intervalIntegrable ..),add_div]

/-- The primitive is centered term by term, even when a frequency
appears more than once in the list. -/
theorem val_primitive (p : Series) (y : ℝ) :
    average (fun x => (val (prim p) y x).re) = 0 ∧
    ∀ x, HasDerivAt (fun s => (val (prim p) y s).re)
      ((val p y x).re - average (fun s => (val p y s).re)) x := by
  induction p with
  | nil =>
    simp only [prim,List.map_nil,val_nil,Complex.zero_re,average,
      intervalIntegral.integral_zero,zero_div,sub_zero]
    exact ⟨True.intro,fun x => hasDerivAt_const x 0⟩
  | cons z p ih =>
    let c := fun _ : ℤ => z.2.2 * (y:ℂ)^z.1
    have split (x : ℝ) : val (z::p) y x =
        factor {z.2.1} c x + val p y x := by simp [val_cons,factor,c]
    have split' (x : ℝ) : val (prim (z::p)) y x =
        factor {z.2.1} (zeroPrim c) x + val (prim p) y x := by
      simp only [prim,List.map_cons,val_cons,factor,Finset.sum_singleton,zeroPrim,c]
      ring
    have h := factor_primitive {z.2.1} c
    constructor
    · simp_rw [split']
      rw [avg_sum (factor_cont ..) (val_x_cont ..),h.1,ih.1,add_zero]
    intro x
    simp_rw [split',split]
    rw [avg_sum (factor_cont ..) (val_x_cont ..)]
    simp only [Complex.add_re]
    apply ((h.2 x).add (ih.2 x)).congr_deriv
    ring

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_dx
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_dy
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_x_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_primitive
