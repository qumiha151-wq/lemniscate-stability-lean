import LengthGrowth.ActualFlow.OdeSpatial
import LengthGrowth.ActualFlow.OdeTraceDiffeo
import Migration.VariationBootstrap
import Migration.VariationTimeIntegral

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngleRecovery
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false

open Parametric LengthGrowth.RotatingFront.Rows.Join
variable {h : ℝ} {n : ℕ} {F G V : Family} {Z : ℝ → ℝ → ℝ}

def omitFirst (Z : ℝ → ℝ → ℝ) : Family := fun z t => Z t z.2

private def values (h : ℝ) (Z : ℝ → ℝ → ℝ) (p : Continuous (Function.uncurry Z)) :
    C(ℝ, TimePath h) :=
  ContinuousMap.curry ⟨fun w : ℝ × Icc (0:ℝ) h => Z w.2 w.1,
    p.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)⟩

private theorem values_deriv (h : ℝ) {D : ℝ → ℝ → ℝ}
    (p : Continuous (Function.uncurry Z)) (q : Continuous (Function.uncurry D))
    (r : ∀ t x, HasDerivAt (Z t) (D t x) x) (x : ℝ) :
    HasDerivAt (values h Z p) (values h D q x) x := by
  let W := values h D q
  have eq : ⇑(values h Z p) = fun u => (∫ y in (0:ℝ)..u, W y) + values h Z p 0 := by
    funext u
    apply ContinuousMap.ext
    intro t
    let L : TimePath h →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
    have v : (∫ y in (0:ℝ)..u, W y) t = ∫ y in (0:ℝ)..u, D t y :=
      (L.intervalIntegral_comp_comm (W.continuous.intervalIntegrable 0 u)).symm
    have dc : Continuous (D t.val) := q.comp (continuous_const.prodMk continuous_id)
    change Z t u = (∫ y in (0:ℝ)..u, W y) t + Z t 0
    rw [v,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => r t y)
      (dc.intervalIntegrable 0 u),sub_add_cancel]
  rw [eq]
  exact (W.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt.add_const _

private theorem values_finite (h : ℝ) (p : OdeSpace n Z) :
    ContDiff ℝ n (values h Z p.base) := by
  induction n generalizing Z with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (values h Z p.base).continuous
  | succ j ih =>
    obtain ⟨D,d,q⟩ := p.step
    have v := values_deriv h p.base q.base d
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x => (v x).differentiableAt,by simp,?_⟩
    rw [show deriv (values h Z p.base)=values h D q.base from funext fun x => (v x).deriv]
    exact ih q

theorem spatial_regular (h : ℝ) (p : AllSpace Z) : Regular h (omitFirst Z) := by
  have sm : ContDiff ℝ ∞ (values h Z p.cont) :=
    contDiff_infty.mpr (fun n => values_finite h (p n))
  exact ⟨fun z => values h Z p.cont z.2,sm.comp contDiff_snd,fun _ _ => rfl⟩

def clip (hh : 0 ≤ h) (F : Family) (t x : ℝ) := F (0,x) (projIcc 0 h hh t)

theorem clip_space (hh : 0 ≤ h) (p : Regular h F) : AllSpace (clip hh F) := by
  apply AllSpace.of_jet
  · intro t
    exact (p.slice_smooth (projIcc 0 h hh t).property).comp (contDiff_const.prodMk contDiff_id)
  · intro j
    have pj : Jets h 0 F := p
    have c : Continuous (projIcc 0 h hh) := continuous_projIcc
    have d : Continuous (fun z : ℝ × ℝ => (((0,z.2):Plane),projIcc 0 h hh z.1)) :=
      (continuous_const.prodMk continuous_snd).prodMk (c.comp continuous_fst)
    exact (pj.jetX j).regular.continuous_joint.comp d

def carried (F : Family) (Z : ℝ → ℝ → ℝ) : Family := fun z t => F (0,Z t z.2) t

theorem carried_regular (hh : 0 ≤ h) (p : Regular h F) (q : AllSpace Z) :
    Regular h (carried F Z) := by
  have v : Jets h 0 (omitFirst (fun t x => clip hh F t (Z t x))) :=
    spatial_regular h ((clip_space hh p).comp q)
  exact (v.congr (G:=carried F Z) (fun z t ht => by
    simp only [omitFirst,clip,carried,projIcc_of_mem hh ht])).regular

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.spatial_regular
#print axioms MigrationGeometry.RestartDuhamel.Charge.clip_space
#print axioms MigrationGeometry.RestartDuhamel.Charge.carried_regular
