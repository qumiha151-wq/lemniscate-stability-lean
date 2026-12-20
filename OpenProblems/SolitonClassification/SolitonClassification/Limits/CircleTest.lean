import SolitonClassification.Limits.PhaseContrast

/-! # An exclusion test stated directly for the original five-component phase paths -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Phased

def full (r : ℝ) (k : Forcing) (f : ℝ → State) :=
  record r k (track r k.1 f)

structure Test (q r ℓ : ℝ) (k : Forcing) (f : ℝ → State) : Prop where
  continuous : Continuous (track r k.1 f)
  zero : Neutral q r ℓ (full r k f)

theorem track_limit {q : ℝ} {r : ℕ → ℝ} {k : ℕ → Forcing} {f : ℕ → ℝ → State}
    (j : Tendsto k atTop (𝓝 0)) (a : Near f (circle q)) (s : ℝ) :
    Tendsto (fun p => track (r p.1) (k p.1).1 (f p.1) p.2) (focus s) (𝓝 (rest q)) :=
  state_limit (((continuous_fst.tendsto _).comp j).comp tendsto_fst)
    (a.sample tendsto_fst Prod.snd) (fun p => r p.1*p.2)

theorem no_pair {q L : ℝ} {r c ℓ : ℕ → ℝ} {k : ℕ → Forcing} {f g : ℕ → ℝ → State}
    {D : ℝ → State} (s : q^2=3*γ)
    (a : Pair r c f g (circle q)) (v : LinearPeriod (circle q) L D)
    (b : ∀ t, Tendsto (fun p => Phased.gap c f g p.1 p.2) (focus t) (𝓝 (D t)))
    (i : Tendsto ℓ atTop (𝓝 L)) (j : Tendsto k atTop (𝓝 0))
    (m : ∀ n, Test q (r n) (ℓ n) (k n) (f n)) (h : ∀ n, Test q (r n) (ℓ n) (k n) (g n)) :
    False := by
  have d := track_limit (r:=r) j a.left
  have e := track_limit (r:=r) j a.right
  have p (x : ℝ) := state_gap (ι:=ℕ × ℝ) (l:=focus x) (z:=D x)
    (e:=fun t : ℕ × ℝ => (k t.1).1) (c:=fun t => c t.1)
    (f:=fun t => f t.1 t.2) (g:=fun t => g t.1 t.2)
    (((continuous_fst.tendsto _).comp j).comp tendsto_fst)
    (a.left.sample tendsto_fst Prod.snd) (a.right.sample tendsto_fst Prod.snd)
    (b x) (fun t => r t.1*t.2)
  obtain ⟨ν,w⟩ := record_gap a.limit (fun n => (m n).continuous) d k
    (fun n => (h n).continuous) e (c:=c) (D:=D) p
  exact exclude (ν:=ν) (c:=c) v s (fun n => (m n).zero) (fun n => (h n).zero)
    a.limit i (record_limit a.limit (fun n => (m n).continuous) d j)
    (record_limit a.limit (fun n => (h n).continuous) e j) w

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.track_limit
#print axioms ClosedSimilarity.Limits.Selected.Response.no_pair
