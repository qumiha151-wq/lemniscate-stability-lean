import Migration.Carrier.NormalFlow.SingleSwitch
import PenalizedMigration.Carrier.UniformWinding

/-! # One switch for all penalties and simultaneous signed traversals -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace NormalFlow
open Gap Gap.Penalty Repeat Degree RestartDuhamel.Charge
variable {X Y : ℝ → ℝ → ℂ} {U : ℝ → ℂ} {ν ζ : ℂ} {S B a Γ T L : ℝ} {n : ℤ}

/-- The physical orbit for a coefficient is chosen before the degree.
Every cover uses the same time, separating line and absolute margin. -/
structure Shared (T Γ B a : ℝ) (U : ℝ → ℂ) : Prop where
  common : Common T Γ B a U
  family : ∃ m : ℤ → ℤ,
    (∀ n : ℤ, n ≠ 0 → |(m n:ℝ)| = |(n:ℝ)| ∧
      length (lap (m n) U) = |(n:ℝ)| * length U ∧
      energy (lap (m n) U) = |(n:ℝ)| * energy U ∧
      (Embedded (lap (m n) U) ↔ |n| = 1)) ∧
    ∀ γ ∈ Icc 0 Γ, ∃ F : ℝ → ℝ → ℂ, Physical T γ F ∧ F 0 = U ∧
      (∀ x, 0 < (U x).im ∧ (F T x).im < -(B * length U + a)) ∧
      ∀ n : ℤ, n ≠ 0 → Physical T γ (covers (m n) F) ∧
        (∀ t ∈ Icc 0 T, Turns (covers (m n) F t) n) ∧
        B * length U + a < gap (-Complex.I) (lap (m n) U) (covers (m n) F T)

theorem shared (h : Common T Γ B a U) (k : 0 ≤ B) : Shared T Γ B a U := by
  choose! m r u j c using fun n (p : n ≠ (0:ℤ)) => choose_lap h.simple p
  refine ⟨h,m,fun n p => ⟨u n p,?_,?_,c n p⟩,?_⟩
  · rw [lap_length h.simple.per h.simple.reg (r n p),u n p]
  · rw [lap_energy h.simple.per (h.smooth.of_le (by decide)) h.simple.regular (r n p),u n p]
  intro γ e
  obtain ⟨F,y,l,b,g⟩ := h.result k e
  refine ⟨F,y,l,fun x => ⟨(g x).1,(g x).2.1⟩,fun n p => ?_⟩
  have w := Signed.physical y (r n p)
  have f : covers (m n) F 0 = lap (m n) U := by rw [covers,l]
  refine ⟨w,fun _ i => preserve (physical_iff.mp w).slab
    (left_mem_Icc.mpr h.duration.le) (by rw [f]; exact j n p) i,?_⟩
  rw [covers,lap_gap h.simple.per (y.slices _ (right_mem_Icc.mpr y.pos.le)).1 (r n p)]
  exact b

theorem Achieved.family (h : Achieved ν B) (k : 0 ≤ B) :
    ∃ D τ σ K : ℝ, 0 < D ∧ 0 < τ ∧ 0 < σ ∧
      ∀ L : ℝ, 0 < L → ∃ U : ℝ → ℂ, length U = L ∧ energy U * L = K ∧
        Shared (L^4*τ) (D/L^2) B (L*σ) U := by
  obtain ⟨T,F,r,δ,p,e,w⟩ := h
  obtain ⟨a,D,τ,σ,_,b,c,f,y⟩ := Winding.length_range e w p e.pos
  refine ⟨D,τ,σ,energy (F a)*length (F a),b,c,f,fun L l => ?_⟩
  obtain ⟨U,u,i,j⟩ := y L l
  exact ⟨U,u,i,shared j k⟩

theorem Switch.common (s : Switch ν ζ Y X S) (k : 0 ≤ B) (g : 0 ≤ Γ) :
    Crossing Γ B := by
  obtain ⟨_,_,_,_,p,e,w⟩ := s.crossing B
  exact Winding.from_window e w p k g

theorem Switch.family (s : Switch ν ζ Y X S) (k : 0 ≤ B) :
    ∃ D τ σ K : ℝ, 0 < D ∧ 0 < τ ∧ 0 < σ ∧
      ∀ L : ℝ, 0 < L → ∃ U : ℝ → ℂ, length U = L ∧ energy U * L = K ∧
        Shared (L^4*τ) (D/L^2) B (L*σ) U :=
  (s.crossing B).family k

theorem Switch.free_degree (s : Switch ν ζ Y X S) (p : n ≠ 0) (l : 0 < L) (k : 0 ≤ B) :
    FreeTarget n B L := by
  obtain ⟨_,_,_,_,q,e,w⟩ := s.crossing (B*|(n:ℝ)|)
  exact Degree.prescribe e p l k w q.le

theorem Switch.penalty_degree (s : Switch ν ζ Y X S) (p : n ≠ 0) (k : 0 ≤ B) (g : 0 ≤ Γ) :
    Signed.Short n Γ B := by
  obtain ⟨_,_,_,_,q,e,w⟩ := s.crossing (B*|(n:ℝ)|)
  exact Signed.short e p k w q g

end NormalFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.NormalFlow.shared
#print axioms MigrationGeometry.Carrier.NormalFlow.Achieved.family
#print axioms MigrationGeometry.Carrier.NormalFlow.Switch.common
#print axioms MigrationGeometry.Carrier.NormalFlow.Switch.family
#print axioms MigrationGeometry.Carrier.NormalFlow.Switch.free_degree
#print axioms MigrationGeometry.Carrier.NormalFlow.Switch.penalty_degree
