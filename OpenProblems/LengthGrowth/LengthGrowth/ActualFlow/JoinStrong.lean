import LengthGrowth.ActualFlow.JoinReal
import LengthGrowth.ActualFlow.JoinRegular
import LengthGrowth.ActualFlow.JoinSize
import LengthGrowth.ActualFlow.JoinTime

/-! Solutions are represented by five spatial derivatives (including
order zero) and one time derivative. All six are padded after differentiation
and have the same exponential weight. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

abbrev Fields := (Fin 5 → Forcing) × Forcing

def Supported (L : ℝ → ℝ) (F : Forcing) : Prop :=
  ∀ᵐ t ∂half, ∀ᵐ x ∂half, L t ≤ x → F t x = 0

structure Regular (a w η : ℝ) (Y : Fields) : Prop where
  realSpace : ∀ i, realLoad (Y.1 i) = Y.1 i
  realTime : realLoad Y.2 = Y.2
  spatial : Spatial (lengthAt a w) Y.1
  temporal : WeakOn a w η (Y.1 0) Y.2
  spaceSupport : ∀ i, Supported (lengthAt a w) (Y.1 i)
  timeSupport : Supported (lengthAt a w) Y.2

def Estimate (Y : Fields) (m : ℝ) : Prop :=
  ∃ U : ℝ → Fin 3 → H, Continuous U ∧
    (∀ᵐ t ∂half, ∀ i : Fin 3, U t i = Y.1 (Fin.castLE (by decide : 3 ≤ 5) i) t) ∧
    ∀ (t : ℝ) (i : Fin 5), ‖Y.1 i‖ + ‖Y.2‖ + ‖U t‖ ≤ m

structure Windows (a w : ℝ) where
  R : Reflect (lengthAt a w)
  d : Cuts (lengthAt a w) a w
  b : Localized (lengthAt a w) domain
  e : Localized (lengthAt a w) evenDomain

variable {a w η : ℝ} {K : D →L[ℂ] H}

theorem length_min (hw : 0 ≤ w) (a t : ℝ) : a ≤ lengthAt a w t :=
  le_add_of_nonneg_right (mul_nonneg hw (le_max_right _ _))

theorem windows (ha : 1 ≤ a) (hw : 0 ≤ w) : Nonempty (Windows a w) := by
  have hc := length_cont a w
  have hL (t) := ha.trans (length_min hw a t)
  obtain ⟨R⟩ := reflect hc
  obtain ⟨d⟩ := cuts hc ha (length_min hw a) w
  obtain ⟨b⟩ := localized domain hc hL
  obtain ⟨e⟩ := localized evenDomain hc hL
  exact ⟨R,d,b,e⟩

variable {c : Chart (farL w + K) η} {r : Chart evenA η}

def Coupled.solution (l : Coupled w η a K c r) (W : Windows a w) :
    Forcing →L[ℝ] Fields :=
  let P := c.P.comp l.left
  let Q := c.Q.comp l.left
  let U := r.P.comp l.right
  let V := r.Q.comp l.right
  let spatial := ContinuousLinearMap.pi fun i : Fin 5 =>
    ((spaceCLM W.R W.b W.e i).restrictScalars ℝ).comp (P.prod U)
  let temporal := ((timeCLM W.R W.d W.e).restrictScalars ℝ).comp ((P.prod Q).prod (U.prod V))
  spatial.prod temporal

theorem Coupled.regular (l : Coupled w η a K c r) (W : Windows a w)
    (ha : 1 ≤ a) (hw : 0 ≤ w) (hA : PreservesReal (farL w + K)) (g : Forcing) :
    Regular a w η (l.solution W g) := by
  have h := c.eq (l.left g)
  have k := r.eq (l.right g)
  have hL (t) := ha.trans (length_min hw a t)
  exact ⟨space_real W.R W.b W.e h k,
    time_real W.R W.d W.e h k (realLoad_eq (realLoad_real _)) (realLoad_eq (realLoad_real _)) hA,
    spatial hL W.R W.b W.e _ _, time_weak ha hw W.R W.d W.b W.e h k,
    space_out hL W.R W.b W.e _ _, time_out hL W.R W.d W.e _ _ _ _⟩

theorem Coupled.estimate (l : Coupled w η a K c r) (W : Windows a w)
    (ha : 1 ≤ a) (hw : 0 ≤ w) (g : Forcing) :
    Estimate (l.solution W g) (fieldBudget c r * ‖g‖) := by
  have hL (t) := ha.trans (length_min hw a t)
  obtain ⟨U,hc,hn,he⟩ := traced (length_cont a w) hL W.R W.b W.e
    (c.trace (l.left g)) (r.trace (l.right g))
  refine ⟨U,hc,he,fun t i => ?_⟩
  exact le_trans (add_le_add le_rfl (hn t)) (l.total_bound W.R W.d W.b W.e ha g i t)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.Coupled.regular
#print axioms LengthGrowth.RotatingFront.Rows.Join.Coupled.estimate
