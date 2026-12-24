import SolitonClassification.Spiral.PositiveTail

/-! # Primitive rotating closed expanders for all large even inflection counts -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

open Ray (topHeight)
variable {d : Family L A q K a b}

open Ray (Jet rate slow fade)
variable {σ ε δ M : ℝ}

theorem Far.outgoing (e : Far z B) (v : 0<B) : ∀ᶠ n in atTop, Outgoing (z n) := by
  obtain ⟨M,l,h⟩ := Shift.tail L K
  have p : 0≤M := le_trans (by linarith only [(z 0).box.one]) l
  filter_upwards [e.compact_positive v (pow_nonneg p 3),e.ratio v,e.pitch_pos v,
    e.large.eventually (eventually_ge_atTop M)] with n j m b k
  refine ⟨j.1,?_⟩
  intro s i
  rcases le_total s (M^3) with a|a
  · exact j.2 _ ⟨i.1,a⟩
  obtain ⟨r,y,rfl⟩ := intermediate_value_Icc k
    (show ContinuousOn (fun t : ℝ => t^3) (Icc M (z n).R) by fun_prop) ⟨a,i.2⟩
  exact Shift.late b m ⟨l.trans y.1,y.2⟩ (h r y.1)

theorem Family.outgoing (d : Family L A q K a b) :
    ∀ᶠ i in atTop, Outgoing (d.arc i) := by
  obtain ⟨_,g,_⟩ := d.inlet
  exact (d.far g).outgoing g.spin_pos

theorem Family.count (d : Family L A q K a b) :
    ∀ᶠ i in atTop, Count (d.profile i) (2*(d.label i+1)) :=
  d.outgoing.mono (fun i f => (d.trip i).count f)

theorem Family.inflections (d : Family L A q K a b) :
    Tendsto (fun i => ((roots (d.profile i)).ncard:ℝ)/(d.profile i).H) atTop (𝓝 kappaStar) := by
  apply d.labels.congr'
  filter_upwards [d.count] with i h
  rw [h.exact_count]
  push_cast
  rfl

end

/-! ## Primitive rotating zero-turn expanders for every sufficiently large even count -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

open Ray (topHeight)
variable {d : Family L A q K a b}

open Ray (Jet rate slow fade)
variable {σ ε δ M : ℝ}

/-- Every sufficiently large even inflection count, in a single family
with the sharp asymptotic laws. The arclength period is primitive. -/
theorem all_counts :
    ∃ (C : ℝ) (N : ℕ) (f : ℕ → Profile), C ≤ -1/100 ∧
      (∀ i, Crossing (f i) ∧ Count (f i) (2*(i+N+1))) ∧
      LimitsAtInfinity C f ∧
      Tendsto (fun i => ((roots (f i)).ncard:ℝ)/(f i).H) atTop (𝓝 kappaStar) := by
  obtain ⟨_,_,_,_,_,_,p,g⟩ := parameters
  obtain ⟨m,d,y⟩ := p.family g
  obtain ⟨_,u,_⟩ := d.inlet
  obtain ⟨k,h⟩ := eventually_atTop.1 (d.crossings.and d.count)
  let j (i : ℕ) := i+k
  have e : Tendsto j atTop atTop := tendsto_atTop_mono (fun i => Nat.le_add_right i k) tendsto_id
  refine ⟨_,k+m,d.profile ∘ j,u.negative,?_,(d.limits u).sub e,d.inflections.comp e⟩
  intro i
  obtain ⟨r,s⟩ := h (j i) (Nat.le_add_left k i)
  rw [y,show j i+m=i+(k+m) by unfold j; omega] at s
  exact ⟨r,s⟩

theorem every_large_even :
    ∀ᶠ n : ℕ in atTop, Even n → ∃ w : Profile, Crossing w ∧ Count w n := by
  obtain ⟨_,N,f,_,e,_⟩ := all_counts
  filter_upwards [eventually_ge_atTop (2*(N+1))] with n h
  rintro ⟨k,rfl⟩
  have j : k+k=2*((k-(N+1))+N+1) := by omega
  rw [j]
  exact ⟨_,e _⟩

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Far.outgoing
#print axioms ClosedSimilarity.Limits.Spiral.Family.count
#print axioms ClosedSimilarity.Limits.Spiral.Family.inflections
#print axioms ClosedSimilarity.Limits.Spiral.all_counts
#print axioms ClosedSimilarity.Limits.Spiral.every_large_even
