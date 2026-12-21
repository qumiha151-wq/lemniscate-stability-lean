import Migration.Carrier.ShortChords

/-! # A uniform lower chord ratio implies simplicity during the entire phase interval -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Chord
variable {E : Type} [TopologicalSpace E] {Y Z : E → ℝ → ℂ} {D : ℝ}
  {s t r h : ℝ} {i : E}
variable {X : ℝ → ℂ} {n C ε m : ℝ}

def Separation (X : ℝ → ℂ) (n m : ℝ) : Prop :=
  ∀ s, ∀ h ∈ Icc 0 (n*π), m*h ≤ ‖X (s+h) - X s‖

theorem Separation.simple (a : Separation X n m) (p : 0 < m)
    (q : Function.Periodic X (2*(n*π))) (s : ℝ) :
    InjOn X (Ico s (s+2*(n*π))) := by
  refine injective_period q (fun t h r => ?_) s
  exact sub_ne_zero.mp (norm_pos_iff.mp
    ((mul_pos p r.1).trans_le (a t h (Ioc_subset_Icc_self r))))

variable [CompactSpace E] [Nonempty E]

theorem Family.embedding (u : Family Y Z π) (c : 0 ≤ C) :
    ∃ η R b : ℝ, 0 < η ∧ 0 < R ∧ 0 < b ∧
      ∀ n ≥ R, ∀ i X, Fit (Y i) (Z i) X n C η →
        Separation X n b ∧ ∀ s, InjOn X (Ico s (s+2*(n*π))) := by
  obtain ⟨m,p,a⟩ := u.lower
  have k := drift_pos
  let D := (4*C+1)/(drift*m)
  have d : 0 < D := by unfold D; positivity
  obtain ⟨g,v,w⟩ := wave_lower d
  obtain ⟨z,f,y⟩ := u.minimum_speed
  let η := z*g/4
  have e : 0 < η := by unfold η; positivity
  obtain ⟨δ,j,l⟩ := u.modulus e
  let b := min (drift*m/2) (z*g-2*η)
  have h : 0 < b := lt_min (by positivity) (by unfold η; linarith [mul_pos f v])
  refine ⟨η,D/δ,b,e,div_pos d j,h,fun n r i X q => ?_⟩
  have t : D ≤ δ*n := (div_le_iff₀' j).mp r
  have s : Separation X n b := by
    intro x H u'
    rcases le_total H D with o|o
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) u'.1).trans
        (Chord.short q v w (l i) (y i) t ⟨u'.1,o⟩ x)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) u'.1).trans
      (long q p (a i) u' o x)
  exact ⟨s,s.simple h q.per⟩

end Chord

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Chord.Family.embedding
