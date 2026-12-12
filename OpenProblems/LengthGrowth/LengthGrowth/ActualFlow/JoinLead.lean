import LengthGrowth.ActualFlow.JoinPartition
import LengthGrowth.ActualFlow.JoinRestrict
import LengthGrowth.ActualFlow.JoinOps

/-! The leading operator acts on pairs of half-line curves. Only the
observed equation is projected to the real moving interval. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

variable {V : Submodule ℂ Jet} {L : ℝ → ℝ} {a w η : ℝ} {A : D →L[ℂ] H}

def observe (R : Reflect L) : Forcing →L[ℝ] Forcing :=
  (R.clip.restrictScalars ℝ).comp realLoad

theorem observe_idem (R : Reflect L) (g : Forcing) :
    observe R (observe R g) = observe R g := by
  change R.clip (realLoad (R.clip (realLoad g))) = R.clip (realLoad g)
  rw [R.clip_real,realLoad_eq (realLoad_real _),R.idem]

theorem observe_ae (R : Reflect L) (g : Forcing) :
    ∀ᵐ t ∂half, ⇑(observe R g t) =ᵐ[half]
      (fun x => if x < L t then ((g t x).re : ℂ) else 0) := by
  filter_upwards [R.twice (realLoad g),realLoad_ae g] with t he ht
  change ⇑(R.T (R.T (realLoad g)) t) =ᵐ[half] _
  rw [ht] at he
  filter_upwards [he,realH_ae (g t)] with x hx h
  rw [hx,h]

def first (d : Cuts L a w) : Forcing →L[ℝ] Forcing := d.splitOp.T.restrictScalars ℝ

def second (R : Reflect L) (d : Cuts L a w) : Forcing →L[ℝ] Forcing :=
  (R.T.comp (ContinuousLinearMap.id ℂ Forcing - d.splitOp.T)).restrictScalars ℝ

theorem first_norm (d : Cuts L a w) (g : Forcing) : ‖first d g‖ ≤ ‖g‖ :=
  (d.splitOp.T.le_opNorm g).trans (mul_le_of_le_one_left (norm_nonneg g) d.splitOp.bound)

theorem second_norm (R : Reflect L) (d : Cuts L a w) (g : Forcing) :
    ‖second R d g‖ ≤ ‖g‖ := by
  let C := ContinuousLinearMap.id ℂ Forcing - d.splitOp.T
  have h : ‖C g‖ ≤ ‖g‖ := (C.le_opNorm g).trans
    (mul_le_of_le_one_left (norm_nonneg g) d.compl_bound)
  exact (R.T.le_opNorm (C g)).trans ((mul_le_of_le_one_left (norm_nonneg _) R.bound).trans h)

def diff (A : V →L[ℂ] H) (p : Time V) (q : Time H) : Forcing :=
  restrictTime q - restrictTime (A.compLp p)

theorem diff_chart {B : V →L[ℂ] H} (c : Chart B η) (g : Forcing) :
    diff B (c.P g) (c.Q g) = realLoad g := by
  rw [diff,chart_eq,add_sub_cancel_right]

def lead (R : Reflect L) (d : Cuts L a w) (A : D →L[ℂ] H)
    (p : Time D) (q : Time H) (u : Time E) (v : Time H) : Forcing :=
  d.win.T (diff A p q) + R.T (d.win.T (diff evenA u v))

theorem lead_exact (R : Reflect L) (d : Cuts L a w) (hL : ∀ t, 1 ≤ L t)
    (c : Chart A η) (r : Chart evenA η) (g : Forcing) :
    lead R d A (c.P (first d g)) (c.Q (first d g))
      (r.P (second R d g)) (r.Q (second R d g)) = observe R g := by
  rw [lead,diff_chart,diff_chart]
  change d.win.T (realLoad (d.splitOp.T g)) +
    R.T (d.win.T (realLoad (R.T (g - d.splitOp.T g)))) = _
  rw [d.splitOp.real,R.real,map_sub,d.splitOp.real]
  exact partition R d.splitOp d.win hL (realLoad g)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.lead_exact
#print axioms LengthGrowth.RotatingFront.Rows.Join.observe_ae
