import SolitonClassification.MomentChoice

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

/-- The test takes an argument giving the accepted extra rows.
This allows the same definition to be used with different proofs of
the underlying consistency criterion. -/
def Criteria (P : Set Row → Prop) (a : Signature) : Prop :=
  P (Set.range lead) ∧
  (∀ n, ∃ j, P (Set.range (prefer n j tie₁ second))) ∧
  (∀ n, ∃ j, P (Set.range (prefer n j tie₂ third))) ∧
  (a 1 = 0 ∨ ∃ q n, P {tie₁ q - margin n})

def Allowed (a : Signature) := Criteria (fun S => Pass S a) a

theorem reduced_test (m : Marked) :
    m.Reduced ↔ m.signature 1=0 ∨ ∃ q n, Meets m {tie₁ q - margin n} := by
  have d : (∃ q n, Meets m {tie₁ q - margin n}) ↔ ¬m.FlatBend := by
    constructor
    · rintro ⟨q,n,h⟩ e
      have r := h _ (Set.mem_singleton _)
      simp only [map_sub,Marked.tie₁_value,Marked.zero₁,Marked.kDiff,e ((q:ℝ)*m.curve.period),sub_self,
        zero_pow (by decide : 2≠0),margin,value_C,Rat.cast_div,Rat.cast_one,
        Rat.cast_add,Rat.cast_natCast] at r
      exact (not_le.mpr (by positivity : (0:ℝ)<1/((n:ℝ)+1))) (sub_nonneg.mp r)
    · intro h
      have v : ∃ q : ℚ, m.kDiff (q*m.curve.period)≠0 := by
        by_contra! e
        apply h
        intro t
        have k := Rat.denseRange_cast.induction_on
          (p:=fun x : ℝ => m.kDiff (x*m.curve.period)=0) (t/m.curve.period)
          (isClosed_eq (m.kDiff_continuous.comp (continuous_id.mul continuous_const))
            continuous_const) e
        rw [div_mul_cancel₀ _ m.curve.period_pos.ne'] at k
        exact (sub_eq_zero.mp k).symm
      obtain ⟨q,hq⟩ := v
      obtain ⟨n,r⟩ := exists_nat_one_div_lt (sq_pos_of_ne_zero hq)
      refine ⟨q,n,?_⟩
      rintro p (rfl : p=tie₁ q-margin n)
      simp only [map_sub,Marked.tie₁_value,Marked.zero₁,margin,value_C,Rat.cast_div,
        Rat.cast_one,Rat.cast_add,Rat.cast_natCast]
      exact sub_nonneg.mpr r.le
  rw [d]
  change (m.FlatBend → m.rot=0) ↔ m.rot=0 ∨ ¬m.FlatBend
  tauto

theorem same_test {m : Marked} (h : m.Anchored) (S : Set Row) :
    Pass S m.signature ↔ Meets m S := by
  rw [pass_iff]
  constructor
  · rintro ⟨n,b,e,d⟩
    rwa [←h.unique b e.symm] at d
  · exact fun d => ⟨m,h,rfl,d⟩

theorem anchored_criterion {m : Marked} (h : m.Anchored) :
    Allowed m.signature ↔ m.Standard := by
  simp only [Allowed,Criteria,same_test h,←reduced_test]
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨h,m.sample_top.mpr ⟨a,b,c⟩,d⟩
  · intro d
    obtain ⟨a,b,c⟩ := m.sample_top.mp d.top
    exact ⟨a,b,c,d.reduced⟩

theorem allowed_iff {a : Signature} :
    Allowed a ↔ ∃! m : Marked, m.Standard ∧ m.signature=a := by
  constructor
  · intro d
    obtain ⟨m,h,rfl,_⟩ := pass_iff.mp d.1
    exact ⟨m,⟨(anchored_criterion h).mp d,rfl⟩,fun n g => g.1.toAnchored.unique h g.2⟩
  · rintro ⟨m,⟨g,rfl⟩,_⟩
    exact (anchored_criterion g.toAnchored).mpr g

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.reduced_test
#print axioms ClosedSimilarity.ShapeMoments.anchored_criterion
#print axioms ClosedSimilarity.ShapeMoments.allowed_iff
