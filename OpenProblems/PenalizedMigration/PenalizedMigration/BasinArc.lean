import PenalizedMigration.BasinJet
import PenalizedMigration.BasinRelabel

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-! Intrinsic launch data in the original labels. The point of label zero
is the chosen origin of arclength. No constant-speed assumption is made. -/
open Flow MaterialGauge

structure Loop (y : ℝ → ℂ) : Prop where
  periodic : Function.Periodic y period
  smooth : ContDiff ℝ ∞ y
  regular : ∀ x, deriv y x ≠ 0
  zero : (∫ u in (0:ℝ)..period, speed y u * curvature y u) = 0

def distanceAlong (y : ℝ → ℂ) (x : ℝ) := ∫ u in (0:ℝ)..x, speed y u
def scaleOf (y : ℝ → ℂ) := distanceAlong y period / period
def label (y : ℝ → ℂ) (x : ℝ) := Function.invFun (distanceAlong y) (scaleOf y * x)

def profile (y : ℝ → ℂ) (x : ℝ) := (scaleOf y)^3 * curvatureSecond y (label y x)

variable {y : ℝ → ℂ}
namespace Loop

def still (p : Loop y) : SmoothPeriodicImmersion (univ : Set ℝ) where
  time_open := isOpen_univ
  period := period
  period_pos := period_pos
  position := fun _ => y
  joint_smooth := p.smooth.comp_contDiffOn contDiffOn_snd
  periodic := fun _ _ => p.periodic
  immersion := fun _ _ => p.regular

variable (p : Loop y)
include p

theorem scale_pos : 0 < scaleOf y :=
  uniformRadius_pos p.still (mem_univ (0:ℝ)) period_pos

theorem label_eq : label y = uniformLabel p.still period 0 := by
  have ht := mem_univ (0:ℝ)
  have inv : Function.LeftInverse (invArc p.still 0) (distanceAlong y) :=
    invArc_arc p.still ht
  funext x
  change Function.invFun (distanceAlong y) (scaleOf y*x) =
    invArc p.still 0 (scaleOf y*x)
  generalize scaleOf y*x = s
  have e : distanceAlong y (invArc p.still 0 s) = s := arc_invArc p.still ht s
  exact (congrArg (Function.invFun (distanceAlong y)) e).symm.trans
    (Function.leftInverse_invFun inv.injective _)

theorem label_distance (x : ℝ) : distanceAlong y (label y x) = scaleOf y*x := by
  rw [p.label_eq]
  exact arc_invArc p.still (mem_univ (0:ℝ)) _

theorem label_zero : label y 0 = 0 := by
  rw [p.label_eq,uniformLabel,mul_zero,invArc_on p.still (mem_univ (0:ℝ))]
  exact (p.still.materialSlice (mem_univ (0:ℝ))).inverse_zero

theorem label_onto : Function.Surjective (label y) := by
  rw [p.label_eq]
  exact uniformLabel_onto p.still period_pos (mem_univ _)

theorem label_smooth : ContDiff ℝ ∞ (label y) := by
  rw [p.label_eq]
  exact joint_smooth_space_slice (uniformLabel_smooth p.still period) (mem_univ _)

theorem label_positive : ∀ x, 0 < deriv (label y) x := by
  rw [p.label_eq]
  exact (uniformMap p.still period_pos).positive 0 (mem_univ _)

theorem label_shift : ∀ x, label y (x+period) = label y x + period := by
  rw [p.label_eq]
  exact uniformLabel_period p.still (mem_univ (0:ℝ)) period_pos

theorem chart : ∃ f, Chart (y ∘ label y) (scaleOf y) f := by
  rw [p.label_eq]
  let D := p.still
  let Q := uniformMap D period_pos
  have ht := mem_univ (0:ℝ)
  obtain ⟨θ,sθ,pθ,fθ⟩ := MaterialAngle.exists_periodic_lift D inferInstance ht p.zero
  let L := Q.q 0
  let f := θ 0 ∘ L
  have dL : ContDiff ℝ ∞ L := joint_smooth_space_slice Q.smooth ht
  have df : ContDiff ℝ ∞ f := (joint_smooth_space_slice sθ ht).comp dL
  have pf : Function.Periodic f period := fun s => by
    change θ 0 (Q.q 0 (s+Q.period))=θ 0 (Q.q 0 s)
    rw [Q.degreeOne 0 ht,pθ 0 ht]
  have cper : Function.Periodic (y ∘ L) period := Q.reparam.periodic 0 ht
  refine ⟨f,p.scale_pos,cper,pf,df,?_⟩
  intro x
  have e := position_hasDerivAt (Q.reparam.position_slice_smooth ht) (Q.reparam.immersion 0 ht) x
  rw [uniformMap_speed D period_pos ht,Q.tangent_eq ht] at e
  change HasDerivAt (y ∘ L) (scaleOf y • tangent y (L x)) x at e
  have eq : tangent y (L x)=direction (f x) := fθ 0 ht (L x)
  rwa [eq,Complex.real_smul] at e

end Loop

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Loop.label_distance
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Loop.label_zero
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Loop.chart
