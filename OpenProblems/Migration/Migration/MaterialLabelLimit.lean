import Migration.ForceLobeJet
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace MigrationGeometry.SpiralMaterial

/-- A genuine normal material label follows the one-dimensional autonomous
clock. Two equilibrium barriers confine it and force a finite limit. -/
theorem label_limit_between_equilibria {h ξ : ℝ→ℝ} (smooth : ContDiff ℝ 1 h)
    (d : ∀t,HasDerivAt ξ (h (ξ t)) t) {l r : ℝ}
    (hl : h l=0) (hr : h r=0) (bl : l≤ξ 0) (br : ξ 0≤r) :
    ∃s∈Icc l r,Tendsto ξ atTop (𝓝 s) := by
  have cont := continuous_iff_continuousAt.mpr (fun t=>(d t).continuousAt)
  have fixed (s t : ℝ) (hs : h s=0) (eq : ξ t=s) : ξ=fun _=>s := by
    have op : IsOpen {x | ξ x=s} := by
      apply isOpen_iff_eventually.mpr
      intro y hy
      change ξ y=s at hy
      obtain ⟨K,V,v,lip⟩:=(smooth.contDiffAt (x:=s)).exists_lipschitzOnWith
      have into : ∀ᶠ z in 𝓝 y,ξ z∈V := (d y).continuousAt (hy ▸ v)
      have dc : ∀z : ℝ,HasDerivAt (fun _ : ℝ=>s) (h s) z := fun z=>hs ▸ hasDerivAt_const z s
      exact ODE_solution_unique_of_eventually (v:=fun _=>h) (s:=fun _=>V)
        (Eventually.of_forall (fun _=>lip)) ((Eventually.of_forall d).and into)
        (Eventually.of_forall (fun z=>⟨dc z,mem_of_mem_nhds v⟩)) hy
    have all := IsClopen.eq_univ ⟨isClosed_eq cont continuous_const,op⟩ ⟨t,eq⟩
    exact funext (fun x=>show x∈{u | ξ u=s} from all ▸ mem_univ x)
  by_cases stat : ∃t,h (ξ t)=0
  · obtain ⟨t,ht⟩:=stat
    have eq:=fixed (ξ t) t ht rfl
    refine ⟨ξ 0,⟨bl,br⟩,?_⟩
    rw [eq];exact tendsto_const_nhds
  push Not at stat
  have bounds (t : ℝ) : ξ t∈Icc l r := by
    constructor
    · by_contra! small
      obtain ⟨x,hx⟩:=intermediate_value_univ t 0 cont (show l∈Icc (ξ t) (ξ 0) from ⟨small.le,bl⟩)
      exact stat x (hx ▸ hl)
    · by_contra! large
      obtain ⟨x,hx⟩:=intermediate_value_univ 0 t cont (show r∈Icc (ξ 0) (ξ t) from ⟨br,large.le⟩)
      exact stat x (hx ▸ hr)
  have finish (s : ℝ) (lim : Tendsto ξ atTop (𝓝 s)) : ∃s∈Icc l r,Tendsto ξ atTop (𝓝 s) :=
    ⟨s,isClosed_Icc.mem_of_tendsto lim (Eventually.of_forall bounds),lim⟩
  have hc : Continuous (h ∘ ξ) := smooth.continuous.comp cont
  rcases lt_or_gt_of_ne (stat 0) with neg|pos
  · have anti : Antitone ξ := antitone_of_deriv_nonpos (fun t=>(d t).differentiableAt) (by
      intro t;rw [(d t).deriv];by_contra! bad
      obtain ⟨x,hx⟩:=intermediate_value_univ 0 t hc (show 0∈Icc (h (ξ 0)) (h (ξ t)) from ⟨neg.le,bad.le⟩)
      exact stat x hx)
    exact finish _ (tendsto_atTop_ciInf anti ⟨l,by rintro _ ⟨t,rfl⟩;exact (bounds t).1⟩)
  · have mono : Monotone ξ := monotone_of_deriv_nonneg (fun t=>(d t).differentiableAt) (by
      intro t;rw [(d t).deriv];by_contra! bad
      obtain ⟨x,hx⟩:=intermediate_value_univ t 0 hc (show 0∈Icc (h (ξ t)) (h (ξ 0)) from ⟨bad.le,pos.le⟩)
      exact stat x hx)
    exact finish _ (tendsto_atTop_ciSup mono ⟨r,by rintro _ ⟨t,rfl⟩;exact (bounds t).2⟩)

end MigrationGeometry.SpiralMaterial
#print axioms MigrationGeometry.SpiralMaterial.label_limit_between_equilibria

