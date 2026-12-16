import SolitonClassification.MomentSingle

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {M : ℚ} {m : Marked} {a : Signature} {S : Set Row}

/-- A certificate consists of one strictly containing rational ball
and one rational polynomial identity. -/
def Refutes (M : ℚ) (a : Signature) (S : Set Row) :=
  ∃ (q : Fin 5 → ℚ) (r : ℚ), energy a (center q) < (r:ℝ) ∧
    Cert (ceiling M) (constraints (ceiling M) S) (outside project q r)

theorem refutes_iff : Refutes M a S ↔ ¬acceptedAt M a S := by
  unfold acceptedAt BallTests
  constructor
  · rintro ⟨q,r,e,c⟩ h
    exact e.not_ge (h q r c)
  · intro d
    push Not at d
    obtain ⟨q,r,c,e⟩ := d
    exact ⟨q,r,e,c⟩

theorem anchored_test (h : m.Anchored) (c : m.Reduced) (l : m.curve.period≤(M:ℝ))
    (S : Set Row) : acceptedAt M m.signature S ↔ Meets m S := by
  have p := Rat.cast_pos.mp (m.curve.period_pos.trans_le l)
  refine ⟨fun d => ?_,accepts h c l S⟩
  rw [←same_test h,←recognized_iff]
  exact ⟨_,cap_positive p,d⟩

def Upper (M : ℚ) (a : Signature) (f : Row) (q : ℚ) :=
  Refutes M a {f-C q}

def Lower (M : ℚ) (a : Signature) (f : Row) (q : ℚ) :=
  Refutes M a {C q-f}

theorem upper_iff (h : m.Anchored) (c : m.Reduced) (l : m.curve.period≤(M:ℝ))
    (f : Row) (q : ℚ) :
    Upper M m.signature f q ↔ value m.coordinates f < (q:ℝ) := by
  rw [Upper,refutes_iff,anchored_test h c l]
  simp [Meets,sub_nonneg]

theorem lower_iff (h : m.Anchored) (c : m.Reduced) (l : m.curve.period≤(M:ℝ))
    (f : Row) (q : ℚ) :
    Lower M m.signature f q ↔ (q:ℝ) < value m.coordinates f := by
  rw [Lower,refutes_iff,anchored_test h c l]
  simp [Meets,sub_nonneg]

def Approx (M : ℚ) (a : Signature) (f : Row) (e q : ℚ) :=
  Lower M a f (q-e) ∧ Upper M a f (q+e)

theorem approx_iff (h : m.Anchored) (c : m.Reduced) (l : m.curve.period≤(M:ℝ))
    (f : Row) (e q : ℚ) :
    Approx M m.signature f e q ↔ |value m.coordinates f-q|<(e:ℝ) := by
  rw [Approx,lower_iff h c l,upper_iff h c l,abs_lt,Rat.cast_sub,Rat.cast_add]
  constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith

theorem arbitrary_accuracy (h : m.Anchored) (c : m.Reduced) (l : m.curve.period≤(M:ℝ))
    (f : Row) {e : ℚ} (he : 0<e) : ∃ q, Approx M m.signature f e q := by
  have d : (0:ℝ)<e := Rat.cast_pos.mpr he
  let u := value m.coordinates f
  obtain ⟨q,g,t⟩ := exists_rat_btwn (show u-e<u+e by linarith)
  rw [←show value m.coordinates f=u from rfl] at g t
  exact ⟨q,(approx_iff h c l f _ _).mpr (abs_lt.mpr ⟨by linarith,by linarith⟩)⟩

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.refutes_iff
#print axioms ClosedSimilarity.ShapeMoments.upper_iff
#print axioms ClosedSimilarity.ShapeMoments.lower_iff
#print axioms ClosedSimilarity.ShapeMoments.approx_iff
#print axioms ClosedSimilarity.ShapeMoments.arbitrary_accuracy
