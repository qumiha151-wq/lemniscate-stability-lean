import PenalizedMigration.Carrier.CommonSwitch
import Migration.Carrier.WeightedOval.FreeMigration

/-! # Whole-curve migration from one embedded initial loop for all bounded penalties -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace AnalyticPenalty
open Gap Gap.Penalty NormalFlow Repeat Degree RestartDuhamel.Charge
variable {F : ℝ → ℝ → ℂ} {U : ℝ → ℂ} {n : ℤ} {L B Γ T γ a R : ℝ}

/-- One initial parametrization, one horizontal line, one time and one positive margin
work for all nonnegative coefficients up to the prescribed bound. -/
theorem crossing (k : 0≤B) (g : 0≤Γ) : Crossing Γ B := by
  obtain ⟨_,_,_,s⟩ := WeightedOval.exists_switch
  exact s.common k g

/-- The time and allowed penalty have the sharp scaling dimensions.
For each coefficient the same orbit also realizes all signed traversals. -/
theorem shared_family (k : 0≤B) :
    ∃ D τ σ K : ℝ, 0<D ∧ 0<τ ∧ 0<σ ∧
      ∀ L : ℝ, 0<L → ∃ U : ℝ → ℂ, length U=L ∧ energy U*L=K ∧
        Shared (L^4*τ) (D/L^2) B (L*σ) U := by
  obtain ⟨_,_,_,s⟩ := WeightedOval.exists_switch
  exact s.family k

/-- Fix the signed turning first. The requested relative gap is now measured
against the total initial length including every traversal. -/
theorem signed_family (d : n≠0) (k : 0≤B) :
    ∃ D τ σ K : ℝ, 0<D ∧ 0<τ ∧ 0<σ ∧
      ∀ L : ℝ, 0<L → ∃ U : ℝ → ℂ, length U=L ∧ energy U*L=K ∧
        Signed.Target n (L^4*τ) (D/L^2) B (L*σ) U := by
  obtain ⟨_,_,_,s⟩ := WeightedOval.exists_switch
  obtain ⟨T,F,r,δ,p,e,w⟩ := s.crossing (B*|(n:ℝ)|)
  obtain ⟨a,D,τ,σ,_,i,j,v,t⟩ := Signed.budget e d k w p e.pos
  exact ⟨D,τ,σ,(n:ℝ)^2*(energy (F a)*length (F a)),i,j,v,t⟩

theorem short_lengths (d : n≠0) (k : 0≤B) (g : 0≤Γ) : Signed.Short n Γ B := by
  obtain ⟨_,_,_,s⟩ := WeightedOval.exists_switch
  exact s.penalty_degree d k g

/-- The initial interval of simplicity may depend on the coefficient. -/
def Oriented (n : ℤ) (T Γ B a : ℝ) (U : ℝ → ℂ) :=
  0<T ∧ 0<a ∧ Embedded U ∧ ContDiff ℝ ∞ U ∧ Turns U n ∧
    ∀ γ∈Icc 0 Γ, ∃ F r, Evolution (Penalty.speed γ) T F ∧ F 0=U ∧ r∈Ioo 0 T ∧
      (∀ t∈Icc 0 r, Embedded (F t)) ∧ (∀ t∈Icc 0 T, Turns (F t) n) ∧
      B*length U+a < gap (-Complex.I) U (F T) ∧
      ∀ x, 0<(U x).im ∧ (F T x).im < -(B*length U+a) ∧ (F T x).im < 0

theorem simple_target (d : |n|=1) (g : 0≤Γ) (t : Signed.Target n T Γ B a U) :
    Oriented n T Γ B a U := by
  have h := t.simple.mpr d
  refine ⟨t.duration,t.margin,h,?_,t.start,?_⟩
  · obtain ⟨F,v,w,_⟩ := t.flows 0 (left_mem_Icc.mpr g)
    rw [←w]
    exact Gap.trace v.smooth (left_mem_Icc.mpr v.pos.le)
  intro γ e
  obtain ⟨F,v,w,b,q,z⟩ := t.flows γ e
  have s := physical_iff.mp v
  obtain ⟨r,y,j⟩ := WeightedOval.early s (w.symm ▸ h)
  exact ⟨F,r,s,w,y,j,b,q,z⟩

/-- Select the loop and the observation time using only its length, the ratio
and the orientation. Every smaller allowed coefficient interval uses them unchanged. -/
theorem oriented_family (d : |n|=1) (k : 0≤B) :
    ∃ D τ σ K : ℝ, 0<D ∧ 0<τ ∧ 0<σ ∧
      ∀ L : ℝ, 0<L → ∃ U : ℝ → ℂ, length U=L ∧ energy U*L=K ∧
        ∀ Γ : ℝ, 0≤Γ → Γ*L^2≤D → Oriented n (L^4*τ) Γ B (L*σ) U := by
  have i : n≠0 := fun e => by simp [e] at d
  obtain ⟨D,τ,σ,K,p,q,v,f⟩ := signed_family i k
  refine ⟨D,τ,σ,K,p,q,v,fun L l => ?_⟩
  obtain ⟨U,u,w,s⟩ := f L l
  exact ⟨U,u,w,fun _ j b => simple_target d j
    (s.restrict ((le_div_iff₀ (sq_pos_of_pos l)).mpr b))⟩

theorem oriented (d : |n|=1) (k : 0≤B) (g : 0≤Γ) :
    ∃ T a U, Oriented n T Γ B a U := by
  have i : n≠0 := fun e => by simp [e] at d
  obtain ⟨_,_,_,s⟩ := (short_lengths i k g).example
  exact ⟨_,_,_,simple_target d g s⟩

end AnalyticPenalty

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.AnalyticPenalty.crossing
#print axioms MigrationGeometry.Carrier.AnalyticPenalty.shared_family
#print axioms MigrationGeometry.Carrier.AnalyticPenalty.signed_family
#print axioms MigrationGeometry.Carrier.AnalyticPenalty.short_lengths
#print axioms MigrationGeometry.Carrier.AnalyticPenalty.simple_target
#print axioms MigrationGeometry.Carrier.AnalyticPenalty.oriented_family
#print axioms MigrationGeometry.Carrier.AnalyticPenalty.oriented
