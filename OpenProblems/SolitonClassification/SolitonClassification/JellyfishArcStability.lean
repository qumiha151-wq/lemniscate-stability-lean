import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace ClosedSimilarity.JellyfishSector

/-- Strict positivity away from a seam survives uniform convergence in value
and derivative. A positive transverse derivative is needed only at the
zero endpoint, so the limiting derivative may vanish in the interior. -/
theorem stable_seam_distance {ι : Type*} {l : Filter ι} {F dF : ι → ℝ → ℝ} {Y dY : ℝ → ℝ}
    (value : TendstoUniformlyOn F Y l (Icc 0 1))
    (derivative : TendstoUniformlyOn dF dY l (Icc 0 1))
    (DF : ∀i x, x ∈ Icc (0:ℝ) 1 → HasDerivAt (F i) (dF i x) x)
    (base : ∀i, F i 0=0) (yz : Y 0=0) (yp : 0 < dY 0) (cont : ContinuousAt dY 0)
    (inc : StrictMonoOn Y (Icc 0 1)) : ∀ᶠ i in l, ∀x ∈ Ioc (0:ℝ) 1, 0 < F i x := by
  obtain ⟨r,rp,near⟩:=Metric.eventually_nhds_iff.mp
    (cont.eventually (Ioi_mem_nhds (show dY 0 / 2 < dY 0 by linarith)))
  let h := min (r/2) (1/2)
  have hp : 0<h := lt_min (by linarith) (by norm_num)
  have hr : h<r := (min_le_left _ _).trans_lt (by linarith)
  have h1 : h≤1 := (min_le_right _ _).trans (by norm_num)
  have hY := inc (left_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) ⟨hp.le,h1⟩ hp
  rw [yz] at hY
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp value) (Y h/2) (by linarith),
    (Metric.tendstoUniformlyOn_iff.mp derivative) (dY 0/4) (by linarith)] with i val der
  have mono : StrictMonoOn (F i) (Icc (0:ℝ) h) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun x hx => (DF i x ⟨hx.1,hx.2.trans h1⟩).continuousAt.continuousWithinAt)
    intro x hx
    have inH := interior_subset hx
    have in1 : x∈Icc (0:ℝ) 1 := ⟨inH.1,inH.2.trans h1⟩
    rw [(DF i x in1).deriv]
    have low := near (y:=x) (show dist x 0 < r by simpa [Real.dist_eq,abs_of_nonneg inH.1] using inH.2.trans_lt hr)
    have diff := der x in1
    rw [Real.dist_eq,abs_lt] at diff
    linarith
  intro x hx
  by_cases xh : x≤h
  · have step:=mono (left_mem_Icc.mpr hp.le) ⟨hx.1.le,xh⟩ hx.1
    simpa only [base] using step
  · have yh:=inc.monotoneOn ⟨hp.le,h1⟩ ⟨hx.1.le,hx.2⟩ (le_of_not_ge xh)
    have err:=val x ⟨hx.1.le,hx.2⟩
    rw [Real.dist_eq,abs_lt] at err
    linarith

/-- A uniform derivative margin on a limiting linear coordinate gives an
injective projection, hence an injective perturbed arc. -/
theorem stable_oblique_projection {ι X : Type*} {l : Filter ι} {G : ι → ℝ → X} {p : X → ℝ}
    {dG : ι → ℝ → ℝ} {dY : ℝ → ℝ} {L : ℝ} (pos : 0<L)
    (margin : ∀x∈Icc (0:ℝ) 1, L ≤ dY x)
    (near : TendstoUniformlyOn dG dY l (Icc 0 1))
    (deriv : ∀i x, x∈Icc (0:ℝ) 1 → HasDerivAt (fun t => p (G i t)) (dG i x) x) :
    ∀ᶠ i in l, InjOn (G i) (Icc (0:ℝ) 1) := by
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp near) (L/2) (by linarith)] with i hi
  have st : StrictMonoOn (fun x => p (G i x)) (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun x hx => (deriv i x hx).continuousAt.continuousWithinAt)
    intro x hx
    have inside := interior_subset hx
    rw [(deriv i x inside).deriv]
    have eq := hi x inside
    rw [Real.dist_eq,abs_lt] at eq
    linarith [margin x inside]
  intro x hx y hy same
  exact st.injOn hx hy (congrArg p same)

theorem base_projection_margin {θ : ℝ} (c : 0 ≤ Real.cos θ) (s : 0 ≤ Real.sin θ) :
    1 ≤ Real.cos θ + Real.sin θ := by
  by_contra! lt
  have sq := (sq_lt_sq₀ (add_nonneg c s) (show (0:ℝ)≤1 by norm_num)).mpr lt
  nlinarith [mul_nonneg c s,Real.sin_sq_add_cos_sq θ]

end ClosedSimilarity.JellyfishSector
#print axioms ClosedSimilarity.JellyfishSector.stable_seam_distance
#print axioms ClosedSimilarity.JellyfishSector.stable_oblique_projection
