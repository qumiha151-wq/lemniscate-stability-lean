import SolitonClassification.Turning.Physical

/-! # A dissipation gap without the shape equation -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

namespace Physical
variable (C : ClosedUnitFrenetCurve)

/-- The slope thresholds are expressed in the units obtained by
normalising the length to 2π. All arguments denote physical arc length. -/
structure Crossings (l r : ℝ) : Prop where
  lr : l < r
  rl : r < l+C.period
  kl : C.positionCurvature l = 0
  kr : C.positionCurvature r = 0
  vl : 0.01 < (C.period/(2*π))^2*deriv C.positionCurvature l
  vr : (C.period/(2*π))^2*deriv C.positionCurvature r < -0.01
  pos : ∀ t ∈ Ioo l r,0 < C.positionCurvature t
  neg : ∀ t ∈ Ioo r (l+C.period),C.positionCurvature t < 0

theorem Crossings.arcs {C : ClosedUnitFrenetCurve} {l r : ℝ} (z : Crossings C l r) :
    TwoArcs C.positionCurvature C.period l r :=
  ⟨z.lr,z.rl,fun t h => (z.pos t h).le,fun t h => (z.neg t h).le⟩

theorem roots {l r : ℝ} (z : Pair (k C) (v C) l r) :
    C.positionCurvature (scale C*l)=0 ∧ C.positionCurvature (scale C*r)=0 := by
  rw [C.positionCurvature_eq]
  exact ⟨(mul_eq_zero.mp z.kl).resolve_left (positive C).ne',
    (mul_eq_zero.mp z.kr).resolve_left (positive C).ne'⟩

theorem transport {l r : ℝ} (z : Pair (k C) (v C) l r) :
    Crossings C (scale C*l) (scale C*r) := by
  have h := positive C
  obtain ⟨i,j⟩ := roots C z
  refine ⟨mul_lt_mul_of_pos_left z.lr h,?_,i,j,?_,?_,?_,?_⟩
  · simpa only [mul_add,period] using mul_lt_mul_of_pos_left z.rl h
  · rw [C.positionCurvature_eq,(C.dk _).deriv];exact z.vl
  · rw [C.positionCurvature_eq,(C.dk _).deriv];exact z.vr
  · intro t ht
    have e := z.pos (t/scale C)
      ⟨(lt_div_iff₀' h).mpr ht.1,(div_lt_iff₀' h).mpr ht.2⟩
    rw [k,mul_div_cancel₀ _ h.ne'] at e
    rw [C.positionCurvature_eq]
    exact pos_of_mul_pos_right e h.le
  · intro t ht
    have e := z.neg (t/scale C)
      ⟨(lt_div_iff₀' h).mpr ht.1,(div_lt_iff₀' h).mpr
        (by rw [mul_add,period];exact ht.2)⟩
    rw [k,mul_div_cancel₀ _ h.ne'] at e
    rw [C.positionCurvature_eq]
    exact neg_of_mul_neg_right e h.le

end Physical

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

namespace Physical
variable (C : ClosedUnitFrenetCurve)

theorem inflections
    (zero : (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=0)
    (energy_cap : C.period*bending C ≤ 36*π) (d : loss C ≤ 390) :
    ∃ l r, Crossings C l r := by
  obtain ⟨l,r,z⟩ := robust (closed C zero) (normalized C) (cap C energy_cap) (small_loss C d)
  exact ⟨scale C*l,scale C*r,transport C z⟩

theorem dissipation_gap
    (zero : (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=0)
    (energy_cap : C.period*bending C ≤ 36*π)
    (bad : ¬∃ l r, Crossings C l r) :
    390 < C.period^4*(2*C.period*(∫ s in (0:ℝ)..C.period,C.positionForce s^2)-
        (∫ s in (0:ℝ)..C.period,C.positionCurvature s^2)*
        (∫ s in (0:ℝ)..C.period,C.positionCurvature s*C.positionForce s)) :=
  lt_of_not_ge fun e => bad (inflections C zero energy_cap e)

/-- In free flow one may use the standard length and bending
identities. Here they are explicit hypotheses at a single time. -/
theorem flow_time {L B : ℝ → ℝ} {t : ℝ} (l : L t=C.period) (b : B t=bending C)
    (dl : HasDerivAt L (work C) t) (db : HasDerivAt B (-2*square C) t)
    (zero : (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=0)
    (energy_cap : L t*B t ≤ 36*π)
    (bad : ¬∃ x y, Crossings C x y) :
    deriv (fun u => L u*B u) t < -390/L t^4 := by
  have e := (dl.mul db).deriv
  change deriv (L*B) t < _
  rw [e,l,b,lt_div_iff₀ (pow_pos C.period_pos 4)]
  rw [l,b] at energy_cap
  have h : 390 < loss C := dissipation_gap C zero energy_cap bad
  unfold loss at h
  linarith only [h]

end Physical

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.Physical.transport
#print axioms ClosedSimilarity.Turning.Physical.inflections
#print axioms ClosedSimilarity.Turning.Physical.dissipation_gap
#print axioms ClosedSimilarity.Turning.Physical.flow_time
