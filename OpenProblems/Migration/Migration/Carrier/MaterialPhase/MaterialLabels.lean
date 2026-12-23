import Migration.Carrier.MaterialPhase.ConservedPeriod

/-! # A material lift with conserved normalization, exact time derivative and inverse winding -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MaterialPhase

section
open Correction SlowHeat
variable {X : Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open Chart Modulation
variable {U V : ℝ → ℝ → ℝ}

def SmoothTime (f : ℝ → ℝ) := ∀ t<0, ContDiffAt ℝ ∞ f t

theorem SmoothTime.int (h : SmoothTime f) (r : a<0) (s : b<0) :
    IntervalIntegrable f volume a b := by
  have c : ContinuousOn f (Iio 0) := fun t u => (h t u).continuousAt.continuousWithinAt
  exact (c.mono (ordConnected_Iio.uIcc_subset r s)).intervalIntegrable

def prim (a : ℝ) (f : ℝ → ℝ) (t : ℝ) := ∫ v in a..t, f v

theorem SmoothTime.ftc (h : SmoothTime f) (r : a<0) (b : t<0) :
    HasDerivAt (prim a f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.int r b)
    (ContinuousAt.stronglyMeasurableAtFilter (s:=Iio (0:ℝ)) isOpen_Iio
      (fun t u => (h t u).continuousAt) t b) (h t b).continuousAt

theorem SmoothTime.prim (h : SmoothTime f) (r : a<0) : SmoothTime (MaterialPhase.prim a f) := by
  have d : ContDiffOn ℝ ∞ (MaterialPhase.prim a f) (Iio 0) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Iio]
    exact ⟨fun t u => (h.ftc r u).differentiableAt.differentiableWithinAt,
      ContDiffOn.congr (f:=f) (fun t u => (h t u).contDiffWithinAt)
        (fun t u => (h.ftc r u).deriv)⟩
  exact fun t b => d.contDiffAt (gt_mem_nhds b)

def periodMass (X : Fields) := anti X.m (-1) (2*π)
def densityFactor (X : Fields) := 2*π / periodMass X
def label (X : Fields) (t q : ℝ) := densityFactor X *
  (prim (-1) (fun t => X.I t 0) t + anti X.m t q)

namespace Interior
variable (h : Interior X)
include h

theorem period_pos : 0<periodMass X :=
  intervalIntegral.integral_pos (by positivity) (h.m_cont (by norm_num)).continuousOn
    (fun x _ => (h.m_pos (by norm_num) x).le)
    ⟨0,⟨le_rfl,by positivity⟩,h.m_pos (by norm_num) _⟩

theorem factor_pos : 0<densityFactor X := div_pos (by positivity) h.period_pos

theorem label_smooth : SmoothPast (label X) := by
  have l : SmoothTime (fun t => X.I t 0) := fun _ b => h.current.time b 0
  intro t b q
  have g := l.prim (by norm_num : (-1:ℝ)<0) t b
  exact contDiffAt_const.mul ((g.comp (f:=Prod.fst) (t,q) contDiffAt_fst).add (h.m_smooth.anti t b q))

theorem label_t (b : t<0) (q : ℝ) :
    HasDerivAt (fun v => label X v q) (densityFactor X * X.I t q) t := by
  have l : SmoothTime (fun t => X.I t 0) := fun _ b => h.current.time b 0
  apply (((l.ftc (by norm_num : (-1:ℝ)<0) b).add (h.anti_t b q)).const_mul _).congr_deriv
  rw [add_sub_cancel]

theorem label_q (b : t<0) (q : ℝ) :
    HasDerivAt (label X t) (densityFactor X * X.m t q) q :=
  ((h.m_smooth.anti_q b q).const_add _).const_mul _

end Interior

end

/-! ## Strict order, surjectivity and winding of both material coordinates -/

section
open Correction SlowHeat
variable {X : Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open Chart Modulation
variable {U V : ℝ → ℝ → ℝ}

def angle (X : Fields) (t : ℝ) := Function.invFun (label X t)

theorem full_lift {v : ℝ → ℝ} (c : Continuous v)
    (d : ∀ x, v (x+2*π) = v x + 2*π) : Function.Surjective v := by
  have h : Function.Periodic (fun x => v x - x) (2*π) := by
    intro x
    simp only [d]
    ring
  obtain ⟨K,l⟩ := (isCompact_Icc (a:=0) (b:=0+2*π)).exists_bound_of_continuousOn
    (c.sub continuous_id).continuousOn
  have b (x : ℝ) : -K ≤ v x-x ∧ v x-x ≤ K := by
    obtain ⟨y,w,e⟩ := h.exists_mem_Ico (by positivity) x 0
    rw [e,←abs_le,←Real.norm_eq_abs]
    exact l y (Ico_subset_Icc_self w)
  intro y
  have n : y-K ≤ y+K := by linarith [b y]
  exact intermediate_value_Icc n c.continuousOn
    (show y ∈ Icc (v (y-K)) (v (y+K)) from
      ⟨by linarith [(b (y-K)).2],by linarith [(b (y+K)).1]⟩) |>.imp
        (fun _ w => w.2)

namespace Interior
variable (h : Interior X)
include h

theorem label_shift (b : t<0) (q : ℝ) : label X t (q+2*π) = label X t q + 2*π := by
  have e : anti X.m t (q+2*π) = periodMass X + anti X.m t q :=
    sub_eq_iff_eq_add.mp (h.period b q)
  have z := h.period_pos
  rw [label,label,e,densityFactor]
  field_simp
  ring

theorem label_mono (b : t<0) : StrictMono (label X t) := by
  apply strictMono_of_deriv_pos
  intro q
  rw [(h.label_q b q).deriv]
  exact mul_pos h.factor_pos (h.m_pos b.le q)

theorem label_onto (b : t<0) : Function.Surjective (label X t) :=
  full_lift (h.label_smooth.angle b).continuous (h.label_shift b)

theorem label_angle (b : t<0) (a : ℝ) : label X t (angle X t a) = a :=
  Function.rightInverse_invFun (h.label_onto b) a

theorem angle_label (b : t<0) (q : ℝ) : angle X t (label X t q) = q :=
  Function.leftInverse_invFun (h.label_mono b).injective q

theorem angle_mono (b : t<0) : StrictMono (angle X t) := by
  intro x y z
  apply (h.label_mono b).lt_iff_lt.mp
  rw [h.label_angle b,h.label_angle b]
  exact z

theorem angle_shift (b : t<0) (a : ℝ) : angle X t (a+2*π) = angle X t a + 2*π := by
  apply (h.label_mono b).injective
  rw [h.label_angle b,h.label_shift b,h.label_angle b]

end Interior

end

end MaterialPhase

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.label_smooth
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.label_t
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.label_q
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.label_onto
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.angle_shift
