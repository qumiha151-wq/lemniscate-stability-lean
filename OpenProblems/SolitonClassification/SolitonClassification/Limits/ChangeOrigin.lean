import SolitonClassification.Limits.NoParallel
import SolitonClassification.Limits.GeneratorLimit

/-! # Compactness about arbitrary marks, including marks far from a stress maximum -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 72000

namespace ClosedSimilarity.Limits

def Motion.translate (z : Motion) (x : ℝ) : Motion where
  h := z.h
  hp := z.hp
  D := z.D
  Y t := z.Y (x+t)
  T t := z.T (x+t)
  K t := z.K (x+t)
  J t := z.J (x+t)
  F t := z.F (x+t)
  unit t := z.unit (x+t)
  dY t := (z.dY _).comp_const_add x t
  dT t := (z.dT _).comp_const_add x t
  dK t := (z.dK _).comp_const_add x t
  dJ t := (z.dJ _).comp_const_add x t
  project t := z.project (x+t)

theorem Profile.shift_compact {p : ℕ → Profile}
    (h : Tendsto (fun n => (p n).H) atTop atTop) (x : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Y W,
      Convergence (fun n => (p (φ n)).slow.translate (x (φ n))) Y W := by
  let z n := (p n).slow.translate (x n)
  have j (n : ℕ) : Sized Profile.universal (z n) :=
    ⟨fun _ => (p n).sized.pos _,fun _ => (p n).sized.force _,fun _ => (p n).sized.stress _⟩
  have g : Tendsto (fun n => (z n).h) atTop atTop := h.congr fun n => (p n).A_sq.symm
  exact subsequence Profile.universal_large j g (Profile.pure h)

theorem Convergence.changed_direction {z : ℕ → Motion} {Y W : ℝ → ℂ}
    (a : Convergence z Y W) {δ : ℝ} (d : 0<δ)
    (h : ∀ n t, δ≤(z n).w t) (k : ∀ n t, (z n).w t≤1)
    {b : ℕ → ℂ} (l : Tendsto b atTop (𝓝 1))
    (m : ∀ n, (z n).e (probe δ)=b n*(z n).e 0) : False := by
  have i (t : ℝ) : δ≤‖W t‖ :=
    ge_of_tendsto (a.value t).norm (Eventually.of_forall fun n => h n t)
  have j (t : ℝ) : ‖W t‖≤1 :=
    le_of_tendsto (a.value t).norm (Eventually.of_forall fun n => k n t)
  have u (t : ℝ) : Tendsto (fun n => (z n).e t) atTop (𝓝 (axis W t)) :=
    by simpa only [Function.comp_def] using (a.direction (d.trans_le (i t))).comp (at_focus t)
  apply a.fresh_direction d i j
  have v := l.mul (u 0)
  rw [one_mul] at v
  exact tendsto_nhds_unique (u _) (v.congr fun n => (m n).symm)

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.shift_compact
#print axioms ClosedSimilarity.Limits.Convergence.changed_direction
