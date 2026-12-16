import SolitonClassification.MomentDirections
import SolitonClassification.MomentTransverse

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Images

/-- Only a first derivative at a single time is needed. Tangential
velocities are unrestricted. No labelling information connects the
intermediate times to the similarity parameters. -/
structure Instant (c : ClosedUnitFrenetCurve) (t : ℕ → ℝ)
    (Y : Sequence) (V : ℝ → ℂ) : Prop extends Close c Y where
  positive : ∀ n, 0<t n
  small : Tendsto t atTop (𝓝 0)
  rate : ∀ s, Tendsto (fun n => (t n)⁻¹ • (Y n s-pos c s)) atTop (𝓝 (V s))
  motion : ∀ s, det (tangent c s) (V s) = -c.force s

variable {c : ClosedUnitFrenetCurve} {t : ℕ → ℝ} {Y : Sequence} {V : ℝ → ℂ}

theorem Instant.subseq (h : Instant c t Y V) {φ : ℕ → ℕ} (g : StrictMono φ) :
    Instant c (t ∘ φ) (Y ∘ φ) V :=
  ⟨h.toClose.subseq g,fun n => h.positive (φ n),h.small.comp g.tendsto_atTop,
    fun s => (h.rate s).comp g.tendsto_atTop,h.motion⟩

/-- Transfer of the chord limit through a preimage that may have
a different tangent orientation at the same image point. -/
theorem chord_limit {s r : ℝ} {p : ℕ → ℝ} {a : ℕ → ℂ} {q : ℕ → ℂ} {v : ℂ}
    (good : RegularFibre c s) (e : pos c r=pos c s)
    (g : Tendsto p atTop (𝓝 r)) (l : Tendsto a atTop (𝓝 1))
    (L : Tendsto q atTop (𝓝 v))
    (w : ∀ n, det (a n*dslope (pos c) r (p n)) (q n)=0) :
    det (tangent c s) v=0 := by
  have D := (continuousAt_dslope_same.mpr (pos_rate c r).differentiableAt).tendsto.comp g
  rw [dslope_same,(pos_rate c r).deriv] at D
  have j := l.mul D
  rw [one_mul] at j
  have z := det_cont.continuousAt.tendsto.comp (j.prodMk_nhds L)
  refine parallel_trans (unit c r) (good _ e.symm) ?_
  apply tendsto_nhds_unique z
  exact tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (w n).symm))

end Images

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Images.Instant.subseq
#print axioms ClosedSimilarity.ShapeMoments.Images.chord_limit
