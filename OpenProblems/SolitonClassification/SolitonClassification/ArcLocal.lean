import SolitonClassification.ArcLift

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

def Walk (b : B) (z : ℝ → E) (s t : ℝ) : Prop :=
  ∀ u ∈ uIcc s t, HasDerivAt z (F b (z u)) u

def Reach (b : B) (x : E) (t : ℝ) (y : E) : Prop :=
  ∃ z : ℝ → E, z 0=x ∧ z t=y ∧ Walk b z 0 t

def Good (p : Data) : Prop :=
  ∃ f : Data → E, ContDiffAt ℝ ω f p ∧ ∀ᶠ q in 𝓝 p, Reach q.1 q.2.1 q.2.2 (f q)

theorem trivial_reach (b : B) (x : E) : Reach b x 0 x := by
  let z := fun t : ℝ => x + t • F b x
  have e : z 0=x := by simp [z]
  refine ⟨z,e,e,fun t ht => ?_⟩
  have a : t=0 := by simpa using ht
  rw [a,e]
  simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (F b x)).const_add x)

theorem solved_reach {b : B} {x : E} {r : ℝ} {z : P}
    (h : z = flat x + r • sweep b z) : Reach b x r (sample 1 z) := by
  by_cases hr : r=0
  · subst r
    rw [show sample 1 z=x by rw [h];funext i;simp [sample,flat,extendLine,constant_value]]
    exact trivial_reach _ _
  refine ⟨fun t => sample (t/r) z,by simp only [zero_div,solved_start h],
    by simp only [div_self hr],fun s hs => ?_⟩
  have g : s/r ∈ Ioo (-2:ℝ) 2 := by
    rcases lt_or_gt_of_ne hr with d|d
    · rw [uIcc_of_ge d.le] at hs
      exact ⟨(lt_div_iff_of_neg d).mpr (by linarith [hs.2]),
        (div_lt_iff_of_neg d).mpr (by linarith [hs.1])⟩
    · rw [uIcc_of_le d.le] at hs
      exact ⟨(lt_div_iff₀ d).mpr (by linarith [hs.1]),
        (div_lt_iff₀ d).mpr (by linarith [hs.2])⟩
  simpa only [smul_smul,div_mul_cancel₀ _ hr,one_smul,Function.comp_def] using
    (solved_deriv h g).scomp s ((hasDerivAt_id' s).div_const r)

theorem good_open : IsOpen {p | Good p} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨g,h,f⟩
  filter_upwards [h.eventually (by simp),eventually_eventually_nhds.mpr f] with q d e
  exact ⟨g,d,e⟩

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.trivial_reach
#print axioms ClosedSimilarity.ShapeMoments.Shooting.solved_reach
#print axioms ClosedSimilarity.ShapeMoments.Shooting.good_open
