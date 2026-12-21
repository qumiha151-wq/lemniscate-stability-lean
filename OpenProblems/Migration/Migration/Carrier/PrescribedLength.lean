import Migration.Carrier.MotionSimilarity

/-! # Fix the initial length, the horizontal line and the direction of migration -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R : ℝ}
variable {F : ℝ → ℝ → ℂ} {P Q : (ℝ → ℂ) → ℝ → ℝ}

theorem free_prescribe (h : Evolution freeSpeed R F) (w : Window v r B a (F 0) (F R))
    (p : 0 ≤ B) (q : 0 ≤ a) {L : ℝ} (l : 0 < L) :
    ∃ T : ℝ, ∃ G : ℝ → ℝ → ℂ, Evolution freeSpeed T G ∧
      Embedded (G 0) ∧ length (G 0) = L ∧
      B * L < gap (-Complex.I) (G 0) (G T) ∧
      ∀ x, 0 < (G 0 x).im ∧ (G T x).im < -(B*L) ∧ (G T x).im < 0 := by
  let c := L / length (F 0)
  have o := w.init.length_pos
  have k : 0 < c := div_pos l o
  let S := place r k w.unit
  have t := S.transform h S.free
  have m : Window (-Complex.I) 0 B (c*a) (S.transport F 0) (S.transport F (S.scale^4*R)) := by
    rw [Similarity.at_start,Similarity.at_end]
    exact w.horizontal k
  have b : length (S.transport F 0) = L := by
    rw [Similarity.at_start,Similarity.length]
    exact div_mul_cancel₀ _ o.ne'
  have d := mul_nonneg k.le q
  refine ⟨_,_,t,m.init,b,?_,fun x => ?_⟩
  · linarith [m.strict,congrArg (fun y => B*y) b]
  have j := above_below m (t.per _ (right_mem_Icc.mpr t.pos.le)) p d x
  rw [b] at j
  exact ⟨j.1,by linarith [j.2.1],j.2.2⟩

theorem unbounded_at_length {L : ℝ} (l : 0 < L)
    (z : ∀ B : ℝ, 0 < B → ∃ R F v r a, 0 ≤ a ∧ Evolution freeSpeed R F ∧
      Window v r B a (F 0) (F R)) (H : ℝ) :
    ∃ T : ℝ, ∃ G : ℝ → ℝ → ℂ, Evolution freeSpeed T G ∧
      Embedded (G 0) ∧ length (G 0) = L ∧ H < gap (-Complex.I) (G 0) (G T) ∧
      ∀ x, 0 < (G 0 x).im ∧ (G T x).im < 0 := by
  have p : 0 < (|H|+1)/L := by positivity
  obtain ⟨R,F,v,r,a,q,h,w⟩ := z _ p
  obtain ⟨T,G,t,e,b,j,k⟩ := free_prescribe h w p.le q l
  rw [div_mul_cancel₀ _ l.ne'] at j
  exact ⟨T,G,t,e,b,by linarith [le_abs_self H],fun x => ⟨(k x).1,(k x).2.2⟩⟩

end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.free_prescribe
#print axioms MigrationGeometry.Carrier.Gap.unbounded_at_length
