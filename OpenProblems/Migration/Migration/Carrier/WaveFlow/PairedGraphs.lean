import Migration.Carrier.WaveFlow.PhaseGain

/-! # Matching traces, fifth order errors and separation on the periodic graph -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Combined

/-- One amplitude, with the auxiliary phase run up to time zero and ordinary
motion started on its terminal graph. -/
structure Pair (a C D : ℝ) (H : Auxiliary.Data) (G : Waves) : Prop where
  first : Auxiliary.Estimates a C H
  second : Graph.Estimates a D G

variable {C D : ℝ} {H : Auxiliary.Data} {G : Waves}

def level (a : ℝ) (H : Auxiliary.Data) (G : Waves) (t x : ℝ) :=
  Auxiliary.terminalHeight a H + Graph.height a G t x

theorem common :
    ∃ (K : ℝ → Auxiliary.Data) (L : ℝ → Waves) (δ C D : ℝ),
      0<δ ∧ 0<C ∧ 0<D ∧ K 0 = Auxiliary.base ∧ L 0 = Graph.source 0 0 ∧
      ∀ a : ℝ, |a|≤δ → ContDiffAt ℝ ω K (a^2) ∧ ContDiffAt ℝ ω L (a^2) ∧
        Pair a C D (K (a^2)) (L (a^2)) := by
  obtain ⟨K,d,C,hd,hC,k,b⟩ := Auxiliary.uniform
  obtain ⟨L,e,D,he,hD,l,c⟩ := Graph.uniform
  refine ⟨K,L,min d e,C,D,lt_min hd he,hC,hD,k,l,fun a ha => ?_⟩
  obtain ⟨p,h⟩ := b a (le_min_iff.mp ha).1
  obtain ⟨q,i⟩ := c a (le_min_iff.mp ha).2
  exact ⟨p,q,h,i⟩

theorem sewn (a : ℝ) (H : Auxiliary.Data) (G : Waves) (x : ℝ) :
    level a H G 0 x = Auxiliary.P a H 0 x := by
  rw [level,Auxiliary.terminalHeight,Auxiliary.terminal_mean,Graph.height_start,
    Auxiliary.terminal,add_comm]

theorem limit (a : ℝ) (H : Auxiliary.Data) (G : Waves) (x : ℝ) :
    Tendsto (fun t => level a H G t x) atTop
      (𝓝 (Auxiliary.terminalHeight a H + a^3 * Graph.shift G)) :=
  (Graph.height_limit ..).const_add _

theorem Pair.limit_error (h : Pair a C D H G) :
    |Auxiliary.terminalHeight a H + a^3 * Graph.shift G - a^3/12| ≤ (C+D)*|a|^5 := by
  rw [show Auxiliary.terminalHeight a H + a^3 * Graph.shift G - a^3/12 =
    (Auxiliary.terminalHeight a H-a^3/6) + (a^3*Graph.shift G+a^3/12) by ring,add_mul]
  exact (abs_add_le ..).trans (add_le_add h.first.fifth h.second.limit_error)

theorem Pair.pointwise (h : Pair a C D H G) (ht : 0≤t) (x : ℝ) :
    |level a H G t x - a^3/12| ≤ (C+D)*|a|^5 + D*|a| * fall t := by
  rw [show level a H G t x - a^3/12 =
    (Auxiliary.terminalHeight a H-a^3/6) + (Graph.height a G t x+a^3/12) by
      unfold level; ring,add_mul,add_assoc,fall_eq ht]
  exact (abs_add_le ..).trans (add_le_add h.first.fifth (h.second.pointwise x ht))

theorem Pair.half (h : Pair a C D H G) (ht : 0≤t) (x : ℝ) :
    |Auxiliary.terminalHeight a H / 2 + Graph.height a G t x| ≤
      (C/2+D)*|a|^5 + D*|a| * fall t := by
  have d := h.first.fifth
  have k := h.second.pointwise x ht
  rw [fall_eq ht]
  rw [abs_le] at d k ⊢
  constructor <;> linarith

theorem Pair.positive (h : Pair a C D H G) (ha : 0<a) (hs : (C+D)*a^2 < 1/24) :
    ∀ᶠ t in atTop, ∀ x, a^3/24 < level a H G t x := by
  have k : (C+D)*|a|^5 < a^3/24 := by
    rw [abs_of_pos ha]
    calc
      _ = (C+D)*a^2*a^3 := by ring
      _ < (1/24)*a^3 := mul_lt_mul_of_pos_right hs (by positivity)
      _ = _ := by ring
  have m : Tendsto (fun t => (C+D)*|a|^5 + D*|a| * fall t) atTop (𝓝 ((C+D)*|a|^5)) := by
    simpa only [mul_zero,add_zero] using
      ((fall_limit.const_mul (D*|a|)).const_add ((C+D)*|a|^5))
  filter_upwards [eventually_ge_atTop 0,m.eventually (gt_mem_nhds k)] with t ht b
  intro x
  linarith only [(abs_lt.mp ((h.pointwise ht x).trans_lt b)).1]

end Combined

end

/-! ## Actual uniform separation of the periodic profiles -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Combined

variable {C D : ℝ} {H : Auxiliary.Data} {G : Waves}

theorem Pair.equation (h : Pair a C D H G) (ht : 0<t) (x : ℝ) :
    HasDerivAt (fun s => level a H G s x)
      (Graph.speed (iteratedDeriv 1 (level a H G t) x) (iteratedDeriv 2 (level a H G t) x)
        (iteratedDeriv 3 (level a H G t) x) (iteratedDeriv 4 (level a H G t) x)) t := by
  unfold level
  rw [iteratedDeriv_const_add (by decide : 0<1),iteratedDeriv_const_add (by decide : 0<2),
    iteratedDeriv_const_add (by decide : 0<3),iteratedDeriv_const_add (by decide : 0<4)]
  exact (Graph.equation h.second.solved x ht).const_add _

theorem earlier (a : ℝ) (H : Auxiliary.Data) (ha : 0<a) :
    ∀ᶠ r in atBot, ∀ y, |Auxiliary.P a H r y| < a^3/48 := by
  have k := (fall_limit.comp tendsto_neg_atBot_atTop).mul_const ‖Auxiliary.pulse a H‖
  rw [zero_mul] at k
  filter_upwards [k.eventually_lt_const (by positivity : (0:ℝ)<a^3/48)] with r e
  exact fun y => (view_bound ..).trans_lt e

/-- The two periodic solutions have matching traces. This proves separation
of their graphs, prior to any localization or closing of the graph. -/
theorem separation :
    ∃ (K : ℝ → Auxiliary.Data) (L : ℝ → Waves) (δ C D : ℝ),
      0<δ ∧ 0<C ∧ 0<D ∧
      ∀ a : ℝ, 0<a → a≤δ →
        let H := K (a^2)
        let G := L (a^2)
        Pair a C D H G ∧
        (∀ x, level a H G 0 x = Auxiliary.P a H 0 x) ∧
        (∀ᶠ r in atBot, ∀ᶠ t in atTop, ∀ x y,
          a^3/48 < level a H G t x - Auxiliary.P a H r y) := by
  obtain ⟨K,L,d,C,D,hd,hC,hD,_,_,b⟩ := common
  have e : ∀ᶠ z : ℝ in 𝓝 0, (C+D)*z < 1/24 :=
    (continuousAt_id.const_mul (C+D)).eventually
      (gt_mem_nhds (by simp : (C+D)*(0:ℝ)<1/24))
  obtain ⟨s,hs,m⟩ := uniform_square e
  refine ⟨K,L,min d s,C,D,lt_min hd hs,hC,hD,fun a ha k => ?_⟩
  have u := (b a (by rw [abs_of_pos ha]; exact (le_min_iff.mp k).1)).2.2
  have v := u.positive ha (m a (by rw [abs_of_pos ha]; exact (le_min_iff.mp k).2))
  refine ⟨u,sewn _ _ _,?_⟩
  filter_upwards [earlier a (K (a^2)) ha] with r hr
  filter_upwards [v] with t ht
  intro x y
  linarith only [ht x,(abs_lt.mp (hr y)).2]

end Combined

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Combined.common
#print axioms MigrationGeometry.Carrier.WaveFlow.Combined.sewn
#print axioms MigrationGeometry.Carrier.WaveFlow.Combined.Pair.pointwise
#print axioms MigrationGeometry.Carrier.WaveFlow.Combined.Pair.half
#print axioms MigrationGeometry.Carrier.WaveFlow.Combined.Pair.positive
#print axioms MigrationGeometry.Carrier.WaveFlow.Combined.Pair.equation
#print axioms MigrationGeometry.Carrier.WaveFlow.Combined.separation
