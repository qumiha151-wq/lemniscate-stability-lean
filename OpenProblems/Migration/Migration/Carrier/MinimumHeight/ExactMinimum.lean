import Migration.Carrier.MinimumHeight.NearMinimum

/-! # The exact cubic leading term of the terminal minimum over the whole curve -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MinimumHeight

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open MatchedFlow MaterialPhase
variable {n : ℕ} {F : Pulse.Family} {H : ℝ → ℝ} {Z : ℝ → ℝ → ℂ}
open NormalFlow
open WeightedOval Modulation EvenHeat
variable {T t : ℝ}

def minimum (κ : ℝ) (n : ℕ) (Z : ℝ → ℝ → ℂ) :=
  Gap.bottom Complex.I (Z (horizon n κ)) / amplitude n κ^3

theorem estimate (F : Pulse.Family) (a : 0<κ) (b : κ≤1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ S H G Z, Start F κ n S H G Z →
      minimum κ n Z ∈ Icc (bound F κ n)
        (Background.normalized F n κ + resolution n κ) := by
  obtain ⟨C,i,u⟩ := supply F
  have t : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (budget_eventually i a b),t.eventually (u κ a)]
    with n k s S H G Z h
  have m : 0 < amplitude n κ := by
    rw [amplitude_eq k.large]
    exact pow_pos k.small _
  have o := sandwich (outline h k) s h.motion
  rw [mem_Icc,minimum,le_div_iff₀ (pow_pos m 3),div_le_iff₀ (pow_pos m 3),
    value F k.large,add_mul,Background.normalized,div_mul_cancel₀ _ (pow_pos m 3).ne']
  have v : resolution n κ * amplitude n κ ^ 3 = resolution n κ^37 := by
    rw [amplitude_eq k.large]
    ring
  rw [v]
  exact o

/-- Includes existence at every sufficiently large even frequency and
uniformity over the admissible switch slices and ordinary evolutions. -/
theorem uniform (F : Pulse.Family) (a : 0<κ) (b : κ≤1/10000) (r : 0<e) :
    ∀ᶠ n : ℕ in atTop, Even n →
      (∃ S H G Z, Start F κ n S H G Z) ∧
      ∀ S H G Z, Start F κ n S H G Z →
        0<minimum κ n Z ∧ |minimum κ n Z-F.A.m₀/12| < e := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have u := (Background.shift_limit F a (by linarith only [b])).add (resolution_zero a)
  rw [add_zero] at u
  have i := limit F a b
  have p := F.A.mean_pos
  filter_upwards [MatchedFlow.matched F a b,estimate F a b,
    t.eventually (i.eventually_const_lt (by positivity : 0<F.A.m₀/12)),
    t.eventually (i.eventually_const_lt (sub_lt_self _ r)),
    t.eventually (u.eventually_lt_const (lt_add_of_pos_right _ r))] with n m k j d v h
  constructor
  · obtain ⟨S,H,G,Z,x,_⟩ := m h
    exact ⟨S,H,G,Z,x⟩
  intro S H G Z w
  have y := k _ _ _ _ w
  exact ⟨j.trans_le y.1,abs_lt.mpr ⟨by linarith only [d.trans_le y.1],
    by linarith only [y.2.trans_lt v]⟩⟩

end

/-! ## Convergence for every choice of admissible data and an actual sequence of flows -/

section
open LengthFrame RelativeGraph
variable {N δ κ x y z d a b u q w r s c v m : ℝ}
variable {γ : ℝ → ℂ} {p : ℂ}
variable {f g : ℝ → ℝ} {C D U B : ℝ}
open SlowHeat SlowHeat.Parameters
variable {S : Band} {G : ℝ → ℝ} {e : ℝ}
open MatchedFlow MaterialPhase
variable {n : ℕ} {F : Pulse.Family} {H : ℝ → ℝ} {Z : ℝ → ℝ → ℂ}
open NormalFlow
open WeightedOval Modulation EvenHeat
variable {T t : ℝ}

/-- The minimum is normalized by the cube of the pulse amplitude. -/
theorem along {j : ℕ → ℕ} {X : ℕ → ℝ → ℝ → ℂ}
    (a : 0<κ) (b : κ≤1/10000) (v : Tendsto j atTop atTop)
    (w : ∀ᶠ i in atTop, ∃ S H G, Start F κ (j i) S H G (X i)) :
    Tendsto (fun i => minimum κ (j i) (X i)) atTop (𝓝 (F.A.m₀/12)) := by
  rw [Metric.tendsto_nhds]
  intro ε r
  filter_upwards [v.eventually (uniform F a b r),w] with i p q
  obtain ⟨S,H,G,d⟩ := q
  rw [Real.dist_eq]
  exact ((p d.even).2 S H G (X i) d).2

theorem actual (F : Pulse.Family) (a : 0<κ) (b : κ≤1/10000) :
    ∃ X : ℕ → ℝ → ℝ → ℂ,
      (∀ᶠ i : ℕ in atTop, ∃ S H G, Start F κ (2*i) S H G (X i)) ∧
      Tendsto (fun i : ℕ => minimum κ (2*i) (X i)) atTop (𝓝 (F.A.m₀/12)) ∧
      0<F.A.m₀/12 := by
  have t : Tendsto (fun i : ℕ => 2*i) atTop atTop :=
    tendsto_atTop_mono (f:=fun i : ℕ => i) (fun _ => by omega) tendsto_id
  have l : ∀ᶠ i : ℕ in atTop, ∃ X S H G, Start F κ (2*i) S H G X := by
    filter_upwards [t.eventually (MatchedFlow.matched F a b)] with i h
    obtain ⟨S,H,G,X,p,_⟩ := h (even_two_mul i)
    exact ⟨X,S,H,G,p⟩
  obtain ⟨m,p⟩ := eventually_atTop.mp l
  choose! X S H G u using p
  have s : ∀ᶠ i : ℕ in atTop, ∃ S H G, Start F κ (2*i) S H G (X i) :=
    eventually_atTop.mpr ⟨m,fun i k => ⟨S i k,H i,G i,u i k⟩⟩
  exact ⟨X,s,along a b t s,div_pos F.A.mean_pos (by norm_num)⟩

end

end MinimumHeight

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MinimumHeight.estimate
#print axioms MigrationGeometry.Carrier.MinimumHeight.uniform
#print axioms MigrationGeometry.Carrier.MinimumHeight.along
#print axioms MigrationGeometry.Carrier.MinimumHeight.actual
