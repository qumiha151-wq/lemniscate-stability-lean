import Migration.Carrier.AffineCell.PureJunction

/-! # An exact smooth release at the original cell labels -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace AffineCell

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery
variable {r t P D a x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

open Smoothing
variable {V Z : ℝ → ℝ → ℂ} {z : ℂ} {u v : ℝ → ℝ → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℝ → ℝ → E}

variable {A : Slice} {γ : ℝ → ℂ}
open Modulation


open ArcGauge NormalFlow
variable {b : ℝ} {q w p : ℝ → ℝ → ℝ} {i : ℕ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → ℝ → F}

variable {η : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ}

def merge (X Y : ℝ → ℝ → E) (t : ℝ) := if t ≤ 0 then X t else Y t

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem merge_left {X Y : ℝ → ℝ → E} (i : t ≤ 0) : merge X Y t = X t :=
  if_pos i

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem merge_right {X Y : ℝ → ℝ → E} (h : X 0 = Y 0) (i : 0 ≤ t) :
    merge X Y t = Y t := by
  obtain rfl|i := i.eq_or_lt
  · exact (merge_left le_rfl).trans h
  exact if_neg i.not_ge

omit [NormedSpace ℝ E] in
theorem merge_cont {X Y : ℝ → ℝ → E} (c : X 0 = Y 0)
    (h : Continuous (Function.uncurry X)) (k : Continuous (Function.uncurry Y)) :
    Continuous (Function.uncurry (merge X Y)) := by
    have y := h.if_le k continuous_fst (continuous_const (y:=(0:ℝ)))
      (fun z e => by rw [Function.uncurry_apply_pair,Function.uncurry_apply_pair,e,c])
    apply y.congr
    intro z
    change _ = (if z.1 ≤ 0 then X z.1 else Y z.1) z.2
    split <;> rfl

theorem merge_space {X Y : ℝ → ℝ → E} (c : X 0 = Y 0)
    (u : ∀ i, SpaceOrder i X) (v : ∀ i, SpaceOrder i Y) (j : ℕ) :
    SpaceOrder j (merge X Y) := by
  induction j generalizing X Y with
  | zero => exact zero_order (merge_cont c (u 0).cont (v 0).cont)
  | succ j ih =>
    have h := ih (X:=fun t => deriv (X t)) (Y:=fun t => deriv (Y t))
      (congrArg deriv c) (fun i => (u (i+1)).partial) (fun i => (v (i+1)).partial)
    have l : ∀ t x, HasDerivAt (merge X Y t)
        (merge (fun t => deriv (X t)) (fun t => deriv (Y t)) t x) x := by
      intro t x
      unfold merge
      split
      · exact (u 1).d t x
      exact (v 1).d t x
    exact higher_order (merge_cont c (u 0).cont (v 0).cont) l h

theorem merge_pure (c : X 0 = Y 0)
    (u : ∀ i, SpaceOrder i X) (v : ∀ i, SpaceOrder i Y)
    (m : ∀ t ≤ 0, ∀ x, deriv (X t) x ≠ 0) (n : ∀ t ≥ 0, ∀ x, deriv (Y t) x ≠ 0)
    (l : ∀ t < 0, ∀ x, HasDerivAt (fun s => X s x) (normalVector (X t) x) t)
    (r : ∀ t > 0, ∀ x, HasDerivAt (fun s => Y s x) (normalVector (Y t) x) t) :
    ContDiff ℝ ∞ (Function.uncurry (merge X Y)) ∧
      ∀ t x, HasDerivAt (fun s => merge X Y s x) (normalVector (merge X Y t) x) t := by
  apply pure_smooth (merge_space c u v)
  · intro t x
    rcases le_total t 0 with i|i
    · rw [merge_left i]; exact m t i x
    rw [merge_right c i]
    exact n t i x
  intro t k x
  rcases lt_or_gt_of_ne k with i|i
  · rw [merge_left i.le]
    apply (l t i x).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds i] with s e using congrFun (merge_left e.le) x
  rw [merge_right c i.le]
  apply (r t i x).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds i] with s e using congrFun (merge_right c e.le) x

end

/-! ## The incoming and outgoing pure motions meet smoothly at the original cut -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery
variable {r t P D a x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

open Smoothing
variable {V Z : ℝ → ℝ → ℂ} {z : ℂ} {u v : ℝ → ℝ → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℝ → ℝ → E}

variable {A : Slice} {γ : ℝ → ℂ}
open Modulation


open ArcGauge NormalFlow
variable {b : ℝ} {q w p : ℝ → ℝ → ℝ} {i : ℕ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → ℝ → F}

variable {η : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ}

structure Match (P : ℝ) (Z : ℝ → ℝ → ℂ) where
  past : Past P Z
  initial : Launch P (Z 0)
  left : ℝ → ℝ → ℝ
  right : ℝ → ℝ → ℝ
  inward : Labels (holdLeft (compensation Z)) left
  outward : Labels initial.motion.advect right

theorem Past.matching (h : Past P Z) (L : Nonempty (Launch P (Z 0))) :
    Nonempty (Match P Z) := by
  obtain ⟨k⟩ := L
  obtain ⟨u,l⟩ := h.drift.labels
  obtain ⟨v,r⟩ := k.motion.drift.labels
  exact ⟨h,k,u,v,l,r⟩

namespace Match
variable (M : Match P Z)

def incoming (t : ℝ) := holdLeft Z t ∘ M.left t
def outgoingLabel (t : ℝ) := M.right t ∘ M.initial.q
def outgoing (t : ℝ) := M.initial.motion.curve (Z 0 0) t ∘ M.outgoingLabel t
def joined := merge M.incoming M.outgoing

theorem in_start : M.incoming 0 = Z 0 := by
  funext x
  rw [incoming,Function.comp_apply,M.inward.start,holdLeft,min_self]

theorem out_start : M.outgoing 0 = Z 0 := by
  funext x
  rw [outgoing,outgoingLabel,Function.comp_apply,Function.comp_apply,M.outward.start,
    M.initial.start]

theorem agree : M.incoming 0 = M.outgoing 0 := M.in_start.trans M.out_start.symm

theorem out_chart (t : ℝ) : Chart (M.outgoingLabel t) :=
  (M.outward.chart t).comp
    ⟨M.initial.smooth.differentiable (by simp),M.initial.positive,M.initial.shift⟩

theorem in_reg (i : t ≤ 0) (x : ℝ) : deriv (M.incoming t) x ≠ 0 := by
  rw [incoming,holdLeft,min_eq_left i]
  exact (M.inward.chart t).regular (M.past.regular t i) x

theorem out_reg (t x : ℝ) : deriv (M.outgoing t) x ≠ 0 :=
  (M.out_chart t).regular (M.initial.motion.nonzero _ _) x

theorem in_space (j : ℕ) : SpaceOrder j M.incoming :=
  (freeze M.past.smooth j).read (M.inward.space j)

theorem out_space (j : ℕ) : SpaceOrder j M.outgoing := by
  have l : SpaceOrder j (fun _ => ⇑M.initial.q) := by
    apply space_pull continuous_const (W:=fun _ => ⇑M.initial.q) (f:=fun _ => (0:ℝ))
    exact fun _ _ => M.initial.smooth.contDiffAt.comp _ contDiffAt_snd
  exact SpaceOrder.read (W:=M.initial.motion.curve (Z 0 0))
    (fun a b => M.initial.motion.slab _ a b j) ((M.outward.space j).read l)

theorem in_law (i : t < 0) (x : ℝ) :
    HasDerivAt (fun s => M.incoming s x) (normalVector (M.incoming t) x) t := by
  have l := follow_pure (V:=Z) (M.past.smooth _ i.le) (M.inward.chart t)
    (M.inward.rate t) (M.past.erase i.le) x
  rw [incoming,holdLeft,min_eq_left i.le]
  apply l.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds i] with s v
  rw [incoming,holdLeft,min_eq_left v.le]

theorem out_law (i : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => M.outgoing s x) (normalVector (M.outgoing t) x) t :=
  follow_pure (M.initial.motion.smooth (Z 0 0) i) (M.out_chart t)
    (v:=M.initial.motion.advect) (fun y => M.outward.rate t (M.initial.q y))
    (M.initial.motion.erase (Z 0 0) i) x

theorem regularity :
    ContDiff ℝ ∞ (Function.uncurry M.joined) ∧
      ∀ t x, HasDerivAt (fun s => M.joined s x) (normalVector (M.joined t) x) t :=
  merge_pure M.agree M.in_space M.out_space (fun _ => M.in_reg)
    (fun _ _ => M.out_reg _) (fun _ => M.in_law) (fun _ => M.out_law)

end Match

end

end AffineCell

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.AffineCell.merge_space
#print axioms MigrationGeometry.Carrier.AffineCell.merge_pure
#print axioms MigrationGeometry.Carrier.AffineCell.Past.matching
#print axioms MigrationGeometry.Carrier.AffineCell.Match.regularity
