import SolitonClassification.Ray.BoxMiranda
import Mathlib.Tactic.DeriveFintype

/-!
Cyclic gluing. The local estimates for the actual endpoint maps are hypotheses.
The proof handles any finite alternating permutation, including arbitrarily
long cycles. The angular row is not a specified phase.
-/
noncomputable section
open Set
namespace FiveQuestions.Cyclic
set_option maxHeartbeats 600000

inductive Coord (I : Type) where
  | pitch
  | offset (i : I)
  | radius (i : I)
  | phase (i : I)
  | average (i : I)
  | momentum (i : I)
  | radial (i : I)
  deriving Fintype

abbrev Box (I : Type) := Coord I → ℝ

structure MapData (I : Type) where
  left : I → ℝ
  right : I → ℝ
  near : I → ℝ
  far : I → ℝ
  split : I → ℝ
  time : I → ℝ
  angle : I → ℝ
  scale : ℝ

variable {I : Type} [Fintype I]

structure Cycle (I : Type) where
  step : Equiv.Perm I
  odd : I → Bool
  alternate : ∀ i, odd (step i) = !(odd i)

def ref (s : Bool) : ℝ := if s then 1.51755 else -1.51755
def eps (s : Bool) : ℝ := if s then 0.00629 else 0.00705
def margin (s : Bool) : ℝ := if s then 0.00728 else 0.00653
def jm (s : Bool) (z : ℝ) := if s then 0.02763 - 2.28 * z else 0.37765 - 3.92 * z
def jp (s : Bool) (z : ℝ) := if s then 0.73185 - 5.92 * z else 0.38183 - 4.28 * z

theorem adjacent (s : Bool) (z : ℝ) :
    jp s z - jm (!s) z + 2 * (-0.1771 + z) = 0 := by
  cases s <;> simp [jp, jm] <;> ring

theorem gap (s : Bool) : eps (!s) + 0.00002 < margin s := by
  cases s <;> norm_num [eps, margin]

theorem sum_ref (c : Cycle I) : (∑ i, ref (c.odd i)) = 0 := by
  have e := Equiv.sum_comp c.step (fun i => ref (c.odd i))
  have r (i : I) : ref (c.odd (c.step i)) = -ref (c.odd i) := by
    rw [c.alternate]
    cases c.odd i <;> simp [ref]
  simp only [r, Finset.sum_neg_distrib] at e
  linarith only [e]

def MapData.closed (f : MapData I) : Prop :=
  (∑ i, f.angle i) = 0 ∧ ∀ i, f.left i = 0 ∧ f.right i = 0 ∧ f.near i = 0 ∧
    f.far i = 0 ∧ f.time i = 0 ∧ f.split i = 0

def MapData.diff (f : MapData I) (c : Cycle I) (i : I) :=
  f.near i - f.far i - f.scale * (f.left i + f.right i)
    + f.time i - f.time (c.step.symm i)

def MapData.rows (f : MapData I) (c : Cycle I) : Box I
  | .pitch => ∑ i, f.angle i
  | .offset i => f.left (c.step i)
  | .radius i => -f.near i
  | .phase i => f.split i
  | .average i => f.time i
  | .momentum i => f.left (c.step i) - f.right i
  | .radial i => f.diff c i

theorem MapData.recover (f : MapData I) (c : Cycle I) (h : f.rows c = 0) :
    f.closed := by
  have e (x : Coord I) : f.rows c x = 0 := congrFun h x
  have ht (i : I) : f.time i = 0 := e (.average i)
  have hl (i : I) : f.left i = 0 := by
    have h₀ : f.left (c.step (c.step.symm i)) = 0 := e (.offset (c.step.symm i))
    simpa only [Equiv.apply_symm_apply] using h₀
  refine ⟨e .pitch, ?_⟩
  intro i
  have hr : f.right i = 0 := by
    have h₀ : f.left (c.step i) - f.right i = 0 := e (.momentum i)
    linarith only [hl (c.step i), h₀]
  have hn : f.near i = 0 := neg_eq_zero.mp (e (.radius i))
  have hd : f.diff c i = 0 := e (.radial i)
  refine ⟨hl i, hr, hn, ?_, ht i, e (.phase i)⟩
  simpa [diff, hl, hr, hn, ht] using hd

/-- The angle corrections on the short pieces are measured *before*
the other variables are solved for. -/
structure Estimates (c : Cycle I) (a b p : Box I) (f : MapData I) where
  u : I → ℝ
  v : I → ℝ
  law : I → ℝ
  turn : I → ℝ
  first : ∀ i, |u i - jm (c.odd i) (p .pitch)| ≤ eps (c.odd i)
  vlo : ∀ i, p (.momentum i) = a (.momentum i) →
    v i - jp (c.odd i) (p .pitch) ≤ -margin (c.odd i)
  vhi : ∀ i, p (.momentum i) = b (.momentum i) →
    margin (c.odd i) ≤ v i - jp (c.odd i) (p .pitch)
  jump : ∀ i, |f.left (c.step i) - f.right i -
      (v i - u (c.step i) + 2 * (-0.1771 + p .pitch))| ≤ 0.00002
  lowY : ∀ i, p (.radial i) = a (.radial i) → law i ≤ -0.0005
  highY : ∀ i, p (.radial i) = b (.radial i) → 0.0005 ≤ law i
  radialErr : ∀ i, |f.diff c i - law i| ≤ 0.00046
  lowB : p .pitch = a .pitch → ∀ i, turn i - ref (c.odd i) ≤ -0.001
  highB : p .pitch = b .pitch → ∀ i, 0.001 ≤ turn i - ref (c.odd i)
  angularErr : ∀ i, |f.angle i - turn i| ≤ 0.0005
  lowH : ∀ i, p (.offset i) = a (.offset i) → f.left (c.step i) ≤ 0
  highH : ∀ i, p (.offset i) = b (.offset i) → 0 ≤ f.left (c.step i)
  lowR : ∀ i, p (.radius i) = a (.radius i) → 0 ≤ f.near i
  highR : ∀ i, p (.radius i) = b (.radius i) → f.near i ≤ 0
  lowTime : ∀ i, p (.average i) = a (.average i) → f.time i ≤ 0
  highTime : ∀ i, p (.average i) = b (.average i) → 0 ≤ f.time i
  lowPhase : ∀ i, p (.phase i) = a (.phase i) → f.split i ≤ 0
  highPhase : ∀ i, p (.phase i) = b (.phase i) → 0 ≤ f.split i

namespace Estimates
variable {c : Cycle I} {a b p : Box I} {f : MapData I}

theorem lower (w : Estimates c a b p f) (x : Coord I) (eq : p x = a x) :
    f.rows c x ≤ 0 := by
  cases x with
  | pitch =>
    change (∑ i, f.angle i) ≤ 0
    refine le_trans (b := ∑ i, ref (c.odd i)) (Finset.sum_le_sum ?_) (sum_ref c).le
    intro i _
    linarith only [w.lowB eq i, (abs_le.mp (w.angularErr i)).2]
  | momentum i =>
    change f.left (c.step i) - f.right i ≤ 0
    have a₁ := w.first (c.step i)
    rw [c.alternate] at a₁
    linarith only [w.vlo i eq, (abs_le.mp a₁).1, (abs_le.mp (w.jump i)).2,
      adjacent (c.odd i) (p .pitch), gap (c.odd i)]
  | radial i =>
    change f.diff c i ≤ 0
    linarith only [w.lowY i eq, (abs_le.mp (w.radialErr i)).2]
  | offset i => exact w.lowH i eq
  | radius i => exact neg_nonpos.mpr (w.lowR i eq)
  | phase i => exact w.lowPhase i eq
  | average i => exact w.lowTime i eq

theorem upper (w : Estimates c a b p f) (x : Coord I) (eq : p x = b x) :
    0 ≤ f.rows c x := by
  cases x with
  | pitch =>
    change 0 ≤ ∑ i, f.angle i
    refine le_trans (sum_ref c).ge (Finset.sum_le_sum ?_)
    intro i _
    linarith only [w.highB eq i, (abs_le.mp (w.angularErr i)).1]
  | momentum i =>
    change 0 ≤ f.left (c.step i) - f.right i
    have a₁ := w.first (c.step i)
    rw [c.alternate] at a₁
    linarith only [w.vhi i eq, (abs_le.mp a₁).2, (abs_le.mp (w.jump i)).1,
      adjacent (c.odd i) (p .pitch), gap (c.odd i)]
  | radial i =>
    change 0 ≤ f.diff c i
    linarith only [w.highY i eq, (abs_le.mp (w.radialErr i)).1]
  | offset i => exact w.highH i eq
  | radius i => exact neg_nonneg.mpr (w.highR i eq)
  | phase i => exact w.highPhase i eq
  | average i => exact w.highTime i eq

end Estimates

/-- With one cycle, the angular equation closes the whole curve. -/
theorem cyclic_gluing {a b : Box I} (c : Cycle I) (f : Box I → MapData I)
    (hab : a ≤ b)
    (cont : ContinuousOn (fun p => (f p).rows c) (Icc a b))
    (data : ∀ p ∈ Icc a b, Nonempty (Estimates c a b p (f p))) :
    ∃ p ∈ Icc a b, (f p).closed := by
  obtain ⟨p,hp,h⟩ := ClosedSimilarity.Limits.Ray.miranda hab cont
    (fun q hq => (data q hq).some.lower) (fun q hq => (data q hq).some.upper)
  exact ⟨p,hp,(f p).recover c h⟩

#print axioms adjacent
#print axioms gap
#print axioms sum_ref
#print axioms MapData.recover
#print axioms Estimates.lower
#print axioms Estimates.upper
#print axioms cyclic_gluing
end FiveQuestions.Cyclic
