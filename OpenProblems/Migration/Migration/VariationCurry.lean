import Migration.ContinuationHorizon
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Bilinear

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel
open PhysicalModes
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

private abbrev Param := ℝ × ℝ
private abbrev Window := ↥(Icc (0:ℝ) period)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def family {f : Param × ℝ → E} (hf : Continuous f) : C(Param, C(Window, E)) :=
  ContinuousMap.curry
    ⟨fun z : Param × Window => f (z.1, (z.2:ℝ)),
      hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩

private def onParam (G : C(Window, (Param × ℝ) →L[ℝ] E)) (u : Param) : C(Window,E) :=
  ⟨fun x => G x (u,0), G.continuous.clm_apply continuous_const⟩

/-- Restrict the full differential to an increment in the parameter only,
then read its values in the uniform norm. -/
private def collectDerivative :
    C(Window, (Param × ℝ) →L[ℝ] E) →L[ℝ] Param →L[ℝ] C(Window,E) := by
  let L : C(Window, (Param × ℝ) →L[ℝ] E) →ₗ[ℝ] Param →ₗ[ℝ] C(Window,E) :=
    LinearMap.mk₂ ℝ onParam
      (fun _ _ _ => ContinuousMap.ext fun _ => rfl)
      (fun _ _ _ => ContinuousMap.ext fun _ => rfl)
      (fun G u v => ContinuousMap.ext fun x => by
        change G x (u+v,0) = G x (u,0) + G x (v,0)
        rw [←map_add]
        simp)
      (fun c G u => ContinuousMap.ext fun x => by
        change G x (c • u,0) = c • G x (u,0)
        rw [←map_smul]
        simp)
  refine LinearMap.mkContinuous₂ (σ₁₃:=RingHom.id ℝ) (σ₂₃:=RingHom.id ℝ)
    (E:=C(Window, (Param × ℝ) →L[ℝ] E)) (F:=Param) (G:=C(Window,E)) L 1 ?_
  intro G u
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  change ‖G x (u,0)‖ ≤ ‖G‖ * ‖u‖
  apply ((G x).le_opNorm (u,0)).trans
  rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg u)]
  exact mul_le_mul_of_nonneg_right (G.norm_coe_le_norm x) (norm_nonneg _)

private theorem family_derivative {f : Param × ℝ → E} (hf : ContDiff ℝ ∞ f)
    (hc : Continuous (fderiv ℝ f)) (z : Param) :
    HasFDerivAt (family hf.continuous) (collectDerivative (family hc z)) z := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hfd⟩ := Metric.continuousAt_iff.mp (family hc).continuous.continuousAt ε hε
  filter_upwards [Metric.ball_mem_nhds z hδ] with w hw
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2
  intro x
  have cv := (convex_ball z δ).prod (convex_singleton (𝕜:=ℝ) (x:ℝ))
  have bound (p : Param × ℝ) (hp : p ∈ Metric.ball z δ ×ˢ ({(x:ℝ)} : Set ℝ)) :
      ‖fderiv ℝ f p - fderiv ℝ f (z,(x:ℝ))‖ ≤ ε := by
    rcases p with ⟨u,s⟩
    obtain ⟨hu,hs⟩ := hp
    change s = (x:ℝ) at hs
    subst s
    have b := hfd hu
    rw [dist_eq_norm] at b
    exact ((family hc u - family hc z).norm_coe_le_norm x).trans b.le
  have diff := hf.differentiable (by simp)
  have row := cv.norm_image_sub_le_of_norm_fderiv_le'
    (fun p _ => diff p) bound
    (x:=(z,(x:ℝ))) (y:=(w,(x:ℝ))) ⟨Metric.mem_ball_self hδ,rfl⟩ ⟨hw,rfl⟩
  rw [show (w,(x:ℝ)) - (z,(x:ℝ)) = (w-z,(0:ℝ)) by simp,
    Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)] at row
  exact row

private theorem smooth_family (n : ℕ) {f : Param × ℝ → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ n (family hf.continuous) := by
  induction n generalizing E with
  | zero => exact contDiff_zero.mpr (family hf.continuous).continuous
  | succ n ih =>
    have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    have der := family_derivative hf hdf.continuous
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun z => (der z).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (family hf.continuous) =
      collectDerivative ∘ family hdf.continuous from funext fun z => (der z).fderiv]
    exact (ContinuousLinearMap.contDiff (𝕜:=ℝ) (n:=n)
      (E:=C(Window, (Param × ℝ) →L[ℝ] E)) (F:=Param →L[ℝ] C(Window,E))
      (collectDerivative (E:=E))).comp (ih hdf)

/-- On the compact parameter circle a jointly smooth family is smooth as
a map into continuous functions with the supremum norm. -/
theorem smooth_on_compact_parameter {f : (ℝ × ℝ) × ℝ → E} (hf : ContDiff ℝ ∞ f)
    (F : ℝ × ℝ → C(Icc (0:ℝ) period,E)) (rep : ∀ z x, F z x = f (z,(x:ℝ))) :
    ContDiff ℝ ∞ F := by
  rw [show F = ⇑(family hf.continuous) from
    funext fun z => ContinuousMap.ext (rep z)]
  exact contDiff_infty.mpr (fun n => smooth_family n hf)

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.smooth_on_compact_parameter
