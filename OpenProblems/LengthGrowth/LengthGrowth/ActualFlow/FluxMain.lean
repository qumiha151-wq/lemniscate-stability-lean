import LengthGrowth.ActualFlow.FluxBalance

/-! The closure invariant for a curvature evolution. These statements
are conditional on the balance equations, not existence results. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

open Real Matching Corrector

variable {T : ℝ} {l d : ℝ → ℝ} {k h B F : ℝ → ℝ → ℝ}

def ArcBalance (T : ℝ) (l d : ℝ → ℝ) (k h B F : ℝ → ℝ → ℝ) :=
  Balance T l d (fun t => fixedAngle (l t) (k t)) h (fun t x => k t (l t*x)) B F

theorem ArcBalance.conserved (P : ArcBalance T l d k h B F) (hT : 0 ≤ T)
    (hl : 1 ≤ l 0) (hk : IntervalIntegrable (k 0) volume 0 (l 0)) :
    exp (T/2) * position (l T) (k T) = position (l 0) (k 0) := by
  unfold ArcBalance at P
  have e := P.conserved hT (fixed_cont hl hk)
  rw [fixed_projection (l T) (k T),fixed_projection (l 0) (k 0)] at e
  exact e

theorem ArcBalance.closed (P : ArcBalance T l d k h B F) (hT : 0 ≤ T)
    (hl : 1 ≤ l 0) (hk : IntervalIntegrable (k 0) volume 0 (l 0)) :
    position (l T) (k T) = 0 ↔ position (l 0) (k 0) = 0 := by
  rw [← P.conserved hT hl hk,mul_eq_zero]
  simp only [exp_ne_zero, false_or]

theorem ArcBalance.realize (P : ArcBalance T l d k h B F) (hT : 0 ≤ T)
    (hl : 1 ≤ l 0) (hk : IntervalIntegrable (k 0) volume 0 (l 0))
    (hq : position (l 0) (k 0) = 0) (hr : 1 ≤ l T)
    (hi : IntervalIntegrable (k T) volume 0 (l T)) :
    Nonempty (InitialLoop (l T) (k T)) :=
  initial_loop hr hi ((P.closed hT hl hk).mpr hq)

theorem Response.propagate {a : Profile} {R η C K ρ : ℝ} {w v : ℝ → ℝ}
    (P : Response a R η C K (R*ρ) (truncated a R) w v) (hR : 1 ≤ R)
    (g : Forcing) (hg : sqrt R * ‖g‖ ≤ ρ/2)
    (hl : l 0 = R) (hk : k 0 = P.initialK g)
    (hT : 0 ≤ T) (eq : ArcBalance T l d k h B F)
    (hr : 1 ≤ l T) (hi : IntervalIntegrable (k T) volume 0 (l T)) :
    position (l T) (k T) = 0 ∧ Nonempty (InitialLoop (l T) (k T)) := by
  obtain ⟨hf,_,hq⟩ := P.closes g ((uniform_force hR ρ g).mpr hg)
  have hu : 1 ≤ l 0 := hl.symm ▸ hR
  have hv : IntervalIntegrable (k 0) volume 0 (l 0) := by
    rw [hk,hl]
    exact ((truncated_cont a R).intervalIntegrable 0 R).add hf
  have he : position (l 0) (k 0) = 0 := by rw [hl,hk]; exact hq
  exact ⟨(eq.closed hT hu hv).mpr he,eq.realize hT hu hv he hr hi⟩


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ArcBalance.conserved
#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.propagate
