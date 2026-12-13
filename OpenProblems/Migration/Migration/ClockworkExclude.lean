import Migration.ClockworkBarrier
import Migration.ClockworkGauge

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace Panel

open Evolution HeightWeight

variable (P : ℕ → Panel) (k : ℕ → ℝ) (u : ℕ → ℝ → ℝ → ℝ)

/-- It suffices to establish strict bounds at a putative contact, with
all the earlier estimates and non-strict bounds available. -/
structure ContactData (j : ℕ) (a : ℝ) : Prop where
  before : Before P (Guarded P (Check P k u (· < ·))) j a
  previous : Prior P k j a
  lengths : Safe P j a
  current : AllSlices P (Check P k u (· ≤ ·)) j a

def Improvement : Prop :=
  ∀ j ≤ 453, ∀ a ∈ Ioc 0 (P j).S, ContactData P k u j a →
    AllSlices P (Check P k u (· < ·)) j a

def StartsInside : Prop := ∀ j ≤ 453, Check P k u (· < ·) j j (0,0)

variable {P k u}

theorem Plan.exclude (p : Plan P k) (pos : ∀ i ≤ 453, 0 < k i) (m : Models P k u)
    (fit : Supports P k (Check P k u (· < ·))) (start : StartsInside P k u)
    (improve : Improvement P k u) (j : ℕ) (hj : j ≤ 453) :
    ∀ a ∈ Icc 0 (P j).S, AllSlices P (Guarded P (Check P k u (· < ·))) j a := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro b hb
    by_contra bad
    have op (i : ℕ) (hi : i ≤ j) :
        IsOpen {z | Guarded P (Check P k u (· < ·)) j i z} :=
      open_guard (open_align _ (m.error_cont j (hi.trans hj)))
    obtain ⟨a,ha,fail,good⟩ := first_contact P _ op hb bad
    have before : Before P (Guarded P (Check P k u (· < ·))) j a :=
      ⟨fun i hi => ih i hi (by omega),good⟩
    obtain ⟨q,safe⟩ := p.protected pos fit hj ha before
    have strict : AllSlices P (Check P k u (· < ·)) j a := by
      rcases ha.1.eq_or_lt with zero|positive
      · subst a
        intro i hi s hs w
        rcases hi.eq_or_lt with e|l
        · subst i
          have h : s = 0 := le_antisymm (w rfl) hs.1
          subst s
          exact start j hj
        cases j with
        | zero => omega
        | succ n =>
          have all := (before.complete n (by omega) _ (P n).final_mem).extract.1
          exact check_seam (p.joins n (by omega))
            (all i (by omega) s hs (fun e => by subst i; exact hs.2))
      · apply improve j hj a ⟨positive,ha.2⟩
        refine ⟨before,q,safe,limit_slices P _ positive ?_ ?_⟩
        · intro i hi
          exact closed_align _ (m.error_cont j (hi.trans hj))
        · intro v hv i hi s hs w
          exact check_relax _ ((good v hv).extract.1 i hi s hs w)
    exact fail (fun i hi s hs w => ⟨strict i hi s hs w,safe i hi s hs w⟩)

end Panel


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.exclude
