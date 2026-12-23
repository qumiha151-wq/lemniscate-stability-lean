import Migration.Carrier.MaterialPhase.MaterialLabels
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Simultaneous smooth inversion in time and angle with both transport derivatives -/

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

theorem inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : E → E} {x : E} {D : E ≃L[ℝ] E} {S : Set E}
    (c : ContDiffAt ℝ ∞ f x) (d : HasFDerivAt f (D : E →L[ℝ] E) x)
    (s : S ∈ 𝓝 x) (r : LeftInvOn g f S) :
    f '' S ∈ 𝓝 (f x) ∧ ContDiffAt ℝ ∞ g (f x) ∧
    HasFDerivAt g (D.symm : E →L[ℝ] E) (f x) := by
  have n : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let k := c.localInverse d n
  have v : ContDiffAt ℝ ∞ k (f x) := c.to_localInverse d n
  have e : ∀ᶠ y in 𝓝 (f x), k y ∈ S ∧ f (k y) = y := by
    refine Eventually.and (v.continuousAt.preimage_mem_nhds ?_)
      (c.hasStrictFDerivAt' d n).eventually_right_inverse
    rwa [show k (f x) = x from c.localInverse_apply_image d n]
  have w : g =ᶠ[𝓝 (f x)] k := e.mono fun y ⟨i,j⟩ => (congrArg g j.symm).trans (r i)
  exact ⟨e.mono fun y ⟨i,j⟩ => ⟨k y,i,j⟩,v.congr_of_eventuallyEq w,
    (c.hasStrictFDerivAt' d n).to_localInverse.hasFDerivAt.congr_of_eventuallyEq w⟩

def triangular (c d : ℝ) (p : d≠0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun v := (v.1,c*v.1+d*v.2)
  invFun v := (v.1,(v.2-c*v.1)/d)
  map_add' v w := by ext <;> simp; ring
  map_smul' a v := by ext <;> simp; ring
  left_inv v := by ext <;> simp [p]
  right_inv v := by ext <;> simp; field_simp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem total {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : ℝ × ℝ → E} {A B : E} (s : DifferentiableAt ℝ W (t,q))
    (ht : HasDerivAt (fun u => W (u,q)) A t)
    (hq : HasDerivAt (fun u => W (t,u)) B q) (v : ℝ × ℝ) :
    fderiv ℝ W (t,q) v = v.1 • A + v.2 • B := by
  rw [←(partial_t s).unique ht,←(partial_q s).unique hq,
    ←map_smul,←map_smul,←map_add]
  simp [Prod.smul_mk]

end

/-! ## The smooth two-variable material inverse and both of its derivatives -/

section
open Correction SlowHeat
variable {X : Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open Chart Modulation
variable {U V : ℝ → ℝ → ℝ}

def lift (u : ℝ → ℝ → ℝ) (z : ℝ × ℝ) := (z.1,u z.1 z.2)

namespace Interior
variable (h : Interior X)
include h

theorem lift_inverse (b : t<0) (a : ℝ) :
    ContDiffAt ℝ ∞ (lift (angle X)) (t,a) ∧
    HasFDerivAt (lift (angle X))
      ((triangular (densityFactor X * X.I t (angle X t a))
        (densityFactor X * X.m t (angle X t a))
        (mul_pos h.factor_pos (h.m_pos b.le _)).ne').symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) (t,a) := by
  let q := angle X t a
  let F := lift (label X)
  let D := triangular (densityFactor X * X.I t q) (densityFactor X * X.m t q)
    (mul_pos h.factor_pos (h.m_pos b.le _)).ne'
  have c : ContDiffAt ℝ ∞ F (t,q) := contDiffAt_fst.prodMk (h.label_smooth t b q)
  have l := c.differentiableAt (by simp)
  have d : HasFDerivAt F (D : ℝ × ℝ →L[ℝ] ℝ × ℝ) (t,q) := by
    apply l.hasFDerivAt.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    rw [total l ((hasDerivAt_id' t).prodMk (h.label_t b q))
      ((hasDerivAt_const q t).prodMk (h.label_q b q))]
    change _ = (v.1,densityFactor X * X.I t q * v.1 + densityFactor X * X.m t q * v.2)
    simp [Prod.smul_mk,mul_comm]
  have i : LeftInvOn (lift (angle X)) F {z | z.1 < 0} := by
    intro z hz
    exact Prod.ext rfl (h.angle_label hz z.2)
  have v := (inverse c d ((continuous_fst.tendsto (t,q)).eventually (gt_mem_nhds b)) i).2
  rwa [show F (t,q) = (t,a) from Prod.ext rfl (h.label_angle b a)] at v

theorem angle_smooth : SmoothPast (angle X) :=
  fun _ b a => (h.lift_inverse b a).1.snd

theorem angle_a (b : t<0) : Material.InverseSlope X (densityFactor X) t (angle X t) := by
  intro a
  have w := (h.lift_inverse b a).2.snd.comp_hasDerivAt a
    ((hasDerivAt_const a t).prodMk (hasDerivAt_id' a))
  apply w.congr_deriv
  change ((1:ℝ) - _ * 0)/_ = _
  simp

theorem angle_t (b : t<0) (a : ℝ) :
    HasDerivAt (fun v => angle X v a) (-β X t (angle X t a)) t := by
  have w := (h.lift_inverse b a).2.snd.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t a))
  apply w.congr_deriv
  change ((0:ℝ) - _ * 1)/_ = _
  rw [β,zero_sub,mul_one,neg_div,mul_div_mul_left _ _ h.factor_pos.ne']

end Interior

end

end MaterialPhase

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MaterialPhase.inverse
#print axioms MigrationGeometry.Carrier.MaterialPhase.total
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.angle_smooth
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.angle_t
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.angle_a
