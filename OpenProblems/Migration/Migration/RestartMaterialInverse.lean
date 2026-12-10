import Migration.RestartMaterialPrimitive
import Migration.LowDefectMaterialModes
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.MaterialGauge
open Flow

private def triangular (a b:ℝ) (hb:b≠0) : (ℝ×ℝ) ≃L[ℝ] (ℝ×ℝ) where
  toFun:=fun z=>(z.1,a*z.1+b*z.2)
  invFun:=fun z=>(z.1,(z.2-a*z.1)/b)
  left_inv:=by intro z; ext <;> simp [hb]
  right_inv:=by
    intro z
    apply Prod.ext
    · rfl
    · change a*z.1+b*((z.2-a*z.1)/b)=z.2
      field_simp
      ring
  map_add':=by
    intro z w
    ext <;> simp
    ring
  map_smul':=by
    intro r z
    ext <;> simp
    ring
  continuous_toFun:=continuous_fst.prodMk
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
  continuous_invFun:=continuous_fst.prodMk
    ((continuous_snd.sub (continuous_const.mul continuous_fst)).div_const b)

variable {J:Set ℝ} (D:SmoothPeriodicImmersion J)

def arc (t u:ℝ):=spatialPrimitive (fun r=>speed (D.position r)) (t,u)

def invArc (t s:ℝ) : ℝ := by
  classical
  exact if ht:t∈J then (D.materialSlice ht).arclengthInverse s else 0

theorem invArc_on {t:ℝ} (ht:t∈J) : invArc D t=(D.materialSlice ht).arclengthInverse := by
  funext s
  simp only [invArc,dif_pos ht]

theorem arc_invArc {t:ℝ} (ht:t∈J) (s:ℝ) : arc D t (invArc D t s)=s := by
  rw [invArc_on D ht]
  exact (D.materialSlice ht).arclength_inverse_left s

theorem invArc_arc {t:ℝ} (ht:t∈J) (u:ℝ) : invArc D t (arc D t u)=u := by
  rw [invArc_on D ht]
  exact (D.materialSlice ht).arclength_inverse_right u

/-- The inverse of material arclength, already defined on each slice by its
global order isomorphism, is jointly smooth in physical time and arclength. -/
theorem invArc_joint_smooth : ContDiffOn ℝ ∞ (Function.uncurry (invArc D)) (J ×ˢ (univ:Set ℝ)) := by
  let Ω:=J ×ˢ (univ:Set ℝ)
  let f:=fun t=>speed (D.position t)
  let F:=fun z:ℝ×ℝ=>(z.1,arc D z.1 z.2)
  let G:=fun z:ℝ×ℝ=>(z.1,invArc D z.1 z.2)
  have smooth:ContDiffOn ℝ ∞ F Ω:=contDiffOn_fst.prodMk (material_arclength_smooth D)
  have Ωo:IsOpen Ω:=D.time_open.prod isOpen_univ
  intro y hy
  let z:=G y
  have hz:z∈Ω:=⟨hy.1,mem_univ _⟩
  have image:F z=y:=Prod.ext rfl (arc_invArc D hy.1 y.2)
  have sa:ContDiffAt ℝ ∞ F z:=smooth.contDiffAt (Ωo.mem_nhds hz)
  let a:=spatialPrimitive (partialTime f) z
  let b:=f z.1 z.2
  have nz:b≠0:=(speed_pos (D.immersion z.1 hz.1) z.2).ne'
  let e:=triangular a b nz
  have der:HasFDerivAt F (e : (ℝ×ℝ)→L[ℝ](ℝ×ℝ)) z := by
    apply ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
      (derivative_primitive D.time_open (f:=f) D.speed_joint_smooth hz)).congr_fderiv
    apply ContinuousLinearMap.ext
    intro w
    rfl
  have nn:(∞:WithTop ℕ∞)≠0:=by decide
  have left:∀ᶠ u in 𝓝 z,G (F u)=u := by
    filter_upwards [Ωo.mem_nhds hz] with u hu
    exact Prod.ext rfl (invArc_arc D hu.1 u.2)
  have agree:G=ᶠ[𝓝 (F z)] sa.localInverse der nn :=
    (sa.hasStrictFDerivAt' der nn).localInverse_unique left
  have joint:ContDiffAt ℝ ∞ G y:=image ▸ (sa.to_localInverse der nn).congr_of_eventuallyEq agree
  exact (contDiffAt_snd.comp y joint).contDiffWithinAt

end MigrationGeometry.RestartDuhamel.MaterialGauge
#print axioms MigrationGeometry.RestartDuhamel.MaterialGauge.invArc_joint_smooth
