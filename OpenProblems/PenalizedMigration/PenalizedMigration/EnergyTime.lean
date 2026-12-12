import PenalizedMigration.EnergyRemainder
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Time differentiation and the weak angular energy identity. -/
noncomputable section
open Set Real MeasureTheory
namespace PenalizedMigration.AngleEnergy

open scoped Topology

theorem av_derivative {f g : ℝ → ℝ → ℝ}
    (hf : ∀ s, Continuous (f s)) (hg : Continuous (Function.uncurry g))
    (hd : ∀ s x, HasDerivAt (fun t => f t x) (g s x) s) (s : ℝ) :
    HasDerivAt (fun t => av (f t)) (av (g s)) s := by
  have hc := (isCompact_Icc (a := s-1) (b := s+1)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  have hg' : Continuous (g s) := hg.comp (continuous_const.prodMk continuous_id)
  have hmem : Icc (s-1) (s+1) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := f) (F' := g) (a := 0) (b := 1) (bound := fun _ => B)
    hmem (Filter.Eventually.of_forall (fun t => (hf t).aestronglyMeasurable))
    ((hf s).intervalIntegrable ..) hg'.aestronglyMeasurable ?_
    (continuous_const.intervalIntegrable ..) ?_).2
  · refine Filter.Eventually.of_forall (fun x hx t ht => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    exact hB (t,x) ⟨ht,hx.1.le,hx.2⟩
  · exact Filter.Eventually.of_forall (fun x _ t _ => hd t x)

/-- A smooth extension in time. The PDE will only be imposed on a finite interval. -/
structure Path where
  atTime : ℝ → Slice
  qt : ℝ → ℝ → ℝ
  vt : ℝ → ℝ → ℝ
  lt : ℝ → ℝ
  ct : ℝ → ℝ
  cqt : Continuous (Function.uncurry qt)
  cvt : Continuous (Function.uncurry vt)
  cv : Continuous (fun z : ℝ × ℝ => (atTime z.1).v z.2)
  dq : ∀ t x, HasDerivAt (fun s => (atTime s).q x) (qt t x) t
  dv : ∀ t x, HasDerivAt (fun s => (atTime s).v x) (vt t x) t
  dl : ∀ t, HasDerivAt (fun s => (atTime s).L) (lt t) t
  dc : ∀ t, HasDerivAt (fun s => (atTime s).c) (ct t) t
  fixed : ∀ t, (atTime t).μ = (atTime 0).μ

namespace Path

variable (X Y : Path)

def err (t : ℝ) := energy (X.atTime t) (Y.atTime t)
def cross (t x : ℝ) := ((X.atTime t).v x - (Y.atTime t).v x) * (X.vt t x - Y.vt t x)
def growth (t : ℝ) :=
  2*((X.atTime t).L-(Y.atTime t).L)*(X.lt t-Y.lt t) +
  2*((X.atTime t).c-(Y.atTime t).c)*(X.ct t-Y.ct t) +
  2*(av (X.atTime t).q-av (Y.atTime t).q)*(av (X.qt t)-av (Y.qt t)) +
  2*av (X.cross Y t)

theorem dmean (t : ℝ) :
    HasDerivAt (fun s => av (X.atTime s).q) (av (X.qt t)) t :=
  av_derivative (f := fun s => (X.atTime s).q) (fun s => (X.atTime s).cq) X.cqt X.dq t

theorem dmass (t : ℝ) :
    HasDerivAt (fun s => mass (fun x => (X.atTime s).v x - (Y.atTime s).v x))
      (2 * av (X.cross Y t)) t := by
  rw [← av_scale]
  refine av_derivative (f := fun s x => ((X.atTime s).v x - (Y.atTime s).v x)^2)
    (g := fun s x => 2 * X.cross Y s x)
    (fun s => (((X.atTime s).cv).sub ((Y.atTime s).cv)).pow 2)
    ?_ ?_ t
  · unfold Function.uncurry cross
    exact (continuous_const (y := (2:ℝ))).mul ((X.cv.sub Y.cv).mul (X.cvt.sub Y.cvt))
  intro s x
  apply (((X.dv s x).sub (Y.dv s x)).pow 2).congr_deriv
  unfold cross
  norm_num
  ring

theorem derr (t : ℝ) : HasDerivAt (X.err Y) (X.growth Y t) t := by
  have hm : HasDerivAt (fun s => ((X.atTime s).μ - (Y.atTime s).μ)^2) 0 t := by
    simp_rw [X.fixed,Y.fixed]
    exact hasDerivAt_const _ _
  apply ((((hm.add (((X.dl t).sub (Y.dl t)).pow 2)).add
    (((X.dc t).sub (Y.dc t)).pow 2)).add (((X.dmean t).sub (Y.dmean t)).pow 2)).add
    (X.dmass Y t)).congr_deriv
  unfold growth
  norm_num

theorem cerr : Continuous (X.err Y) :=
  continuous_iff_continuousAt.mpr (fun t => (X.derr Y t).continuousAt)

end Path

end PenalizedMigration.AngleEnergy
