import SolitonClassification.ArcAtlas

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Images
variable {c : ClosedUnitFrenetCurve} {z : ℝ → ℂ} {t L : ℝ} {h : ℝ → ℝ}

theorem pos_C_one (c : ClosedUnitFrenetCurve) : ContDiff ℝ 1 (pos c) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun s => (pos_rate c s).differentiableAt,?_⟩
  rw [show deriv (pos c)=tangent c from funext fun s => (pos_rate c s).deriv]
  exact tangent_cont c

theorem branch_speed (d : Regular z 1) (k : ContDiffAt ℝ 1 h t)
    (e : pos c =ᶠ[𝓝 t] z ∘ h) : |deriv h t|=1 := by
  have u := ((d.derivative (h t)).scomp t (k.differentiableAt (by simp)).hasDerivAt).deriv
  have f : ‖deriv (pos c) t‖=1 := by rw [(pos_rate c t).deriv,unit_norm]
  rwa [e.deriv_eq,u,norm_smul,Real.norm_eq_abs,d.rate,mul_one] at f

theorem branch_constant (d : Regular z 1) (k : ContDiffAt ℝ 1 h t)
    (e : pos c =ᶠ[𝓝 t] z ∘ h) : ∀ᶠ x in 𝓝 t, HasDerivAt h (deriv h t) x := by
  have a := branch_speed d k e
  have u : deriv h t≠0 := abs_pos.mp (a ▸ one_pos)
  have f : ContinuousAt (deriv h) t :=
    (k.derivWithin (m:=0) (by simp)).continuousAt
  have g := f.eventually_ne (show deriv h t≠ -deriv h t by intro p;exact u (by linarith))
  filter_upwards [k.eventually (by simp),eventually_eventually_nhds.mpr e,g] with x b y o
  have w := (branch_speed d b y).trans a.symm
  exact (b.differentiableAt (by simp)).hasDerivAt.congr_deriv ((abs_eq_abs.mp w).resolve_right o)

theorem matching_arc (d : Regular z 1) (p : Function.Periodic z L) (l : 0<L)
    (g : Set.range (pos c) ⊆ Set.range z)
    {U : Set ℝ} (u : IsOpen U) (n : U.Nonempty) :
    ∃ t∈U, ∃ s r, |r|=1 ∧ pos c =ᶠ[𝓝 t] z ∘ label s r := by
  obtain ⟨t,b,f,j,e⟩ := branch d p l (pos_cont c) g u n
  let h := f ∘ pos c
  have k : ContDiffAt ℝ 1 h t := (j.contDiffAt).comp t (pos_C_one c).contDiffAt
  refine ⟨t,b,h t-deriv h t*t,deriv h t,branch_speed d k e,?_⟩
  filter_upwards [e,linear_germ (branch_constant d k e)] with x hx a
  change pos c x=z (h x) at hx
  rw [hx,a,Function.comp_apply,label]
  congr 1
  ring

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.pos_C_one
#print axioms ClosedSimilarity.ShapeMoments.Shooting.branch_speed
#print axioms ClosedSimilarity.ShapeMoments.Shooting.branch_constant
#print axioms ClosedSimilarity.ShapeMoments.Shooting.matching_arc
