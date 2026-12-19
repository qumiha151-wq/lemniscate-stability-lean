import SolitonClassification.Limits.ArcQuantities
import SolitonClassification.Limits.BendingRate
import SolitonClassification.Limits.CountRate

/-! # Three simultaneous quantitative laws for every arc of a physical profile -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Profile
variable (p : Profile) (C s t : ℝ)

/-- The frequency uses √2/cycle times the integral of the square root
of the stress. All three inequalities are in the original arclength. -/
structure ArcLaw : Prop where
  bending : |p.arcBending s t/p.A^3-γ*p.arcStress s t|≤
    C*(1/p.H+mesh p.H^2*(t-s))
  turning : |p.arcTurning s t/p.H-π*p.arcFrequency s t|≤
    C*(1/p.H+mesh p.H*(t-s))
  count : ∀ Z, crossings p.c.k ⊆ Z → Z ⊆ {x|p.c.k x=0} →
    (p.zerosOn s t Z).Finite ∧
    |((p.zerosOn s t Z).ncard:ℝ)/p.H-p.arcFrequency s t|≤
      C*(1/p.H+mesh p.H*(t-s))

theorem ArcLaw.crossing_count {p : Profile} {C s t : ℝ} (a : p.ArcLaw C s t) :
    (p.zerosOn s t (crossings p.c.k)).Finite ∧
    |((p.zerosOn s t (crossings p.c.k)).ncard:ℝ)/p.H-p.arcFrequency s t|≤
      C*(1/p.H+mesh p.H*(t-s)) :=
  a.count _ Subset.rfl (fun _ h => h.1)

theorem ArcLaw.distinct_count {p : Profile} {C s t : ℝ} (a : p.ArcLaw C s t) :
    (p.zerosOn s t {x|p.c.k x=0}).Finite ∧
    |((p.zerosOn s t {x|p.c.k x=0}).ncard:ℝ)/p.H-p.arcFrequency s t|≤
      C*(1/p.H+mesh p.H*(t-s)) :=
  a.count _ (fun _ h => h.1) Subset.rfl

end Profile

/-- A single constant for all profiles, all periods, and all subintervals.
No bound on winding, multiplicity or the length of the arc. -/
theorem arc_estimates : ∃ C : ℝ, 0<C ∧ ∀ p : Profile, 1≤p.H →
    ∀ s t : ℝ, s≤t → p.ArcLaw C s t := by
  obtain ⟨B,j,k⟩ := periodic_scalar
    (continuous_iff_continuousAt.mpr fun x => (excess_d x).continuousAt) excess_p
  obtain ⟨T,m,n⟩ := periodic_scalar
    (continuous_iff_continuousAt.mpr fun x => (deviation_d x).continuousAt) deviation_p
  let U := Profile.universal
  let C := max (8*U*B) (max (2*U+8*T) (2*U/cycle+9/spacing U+12))
  have a : 8*U*B≤C := le_max_left _ _
  have b : 2*U+8*T≤C := (le_max_left _ _).trans (le_max_right _ _)
  have c : 2*U/cycle+9/spacing U+12≤C := (le_max_right _ _).trans (le_max_right _ _)
  have u : 0<U := zero_lt_one.trans_le Profile.universal_large
  have v : 0<B := zero_lt_one.trans_le j
  refine ⟨C,lt_of_lt_of_le (by positivity) a,?_⟩
  intro p h s t l
  have w := p.windowData h
  have q : mesh p.H^3=1/p.H := by
    rw [eq_div_iff p.Hp.ne',mul_comm,mesh_eq p.Hp]
  have r := w.pos
  have y := sub_nonneg.mpr l
  constructor
  · rw [←p.arc_bending_eq,←q]
    exact (w.bending_error j k s t l).trans (mul_le_mul_of_nonneg_right a (by positivity))
  · rw [←p.arc_turning_eq,Profile.arcFrequency,←q,mul_div_left_comm,mul_comm _ (π/cycle)]
    exact (w.absolute_error m n s t l).trans (mul_le_mul_of_nonneg_right b (by positivity))
  intro Z i g
  have e := p.zeros_bij Z s t
  obtain ⟨f,d⟩ := w.count_error p.control (p.physical_roots i g) s t l
  refine ⟨e.image_eq ▸ f.image p.arcAt,?_⟩
  rw [←e.ncard_eq,←q,show ∀ N : ℕ, (N:ℝ)/p.H=mesh p.H^3*N by
    intro N;rw [q];ring]
  exact d.trans (mul_le_mul_of_nonneg_right c (by positivity))

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.arc_estimates
#print axioms ClosedSimilarity.Limits.Profile.ArcLaw.crossing_count
#print axioms ClosedSimilarity.Limits.Profile.ArcLaw.distinct_count
