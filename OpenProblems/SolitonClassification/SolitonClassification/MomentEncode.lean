import SolitonClassification.MomentDecode
import SolitonClassification.MomentSpan

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {b : Label → ℝ} {z : ℝ → Slot → ℝ}

theorem rhs_smooth (b : Label → ℝ) {n : WithTop (WithTop ℕ)}
    (c : ∀ i, ContDiff ℝ n (fun t => z t i)) (i : Slot) :
    ContDiff ℝ n (fun t => rhs b (z t) i) := by
  cases i <;> simp only [rhs,field,last] <;> fun_prop

theorem Loop.smooth (d : Loop b z) (i : Slot) :
    ContDiff ℝ ∞ (fun t => z t i) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing i with
  | zero => simpa only [Nat.cast_zero,contDiff_zero] using d.cont i
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t => (d.law i t).differentiableAt,by simp,?_⟩
    have eq : deriv (fun t => z t i) = fun t => rhs b (z t) i := funext fun t => (d.law i t).deriv
    rw [eq]
    exact rhs_smooth b ih i

theorem Loop.bounded (d : Loop b z) :
    ∀ᶠ K : ℝ in atTop, (∀ j, |b j| ≤ K) ∧ (b .len)⁻¹ ≤ K ∧
        ∀ i, SampleBounds (fun t => z t i) (fun t => rhs b (z t) i) K := by
  refine (eventually_all.mpr (fun j => eventually_ge_atTop |b j|)).and
    ((eventually_ge_atTop _).and (eventually_all.mpr ?_))
  intro i
  exact sample_bounds (fun t => congrFun (d.period t) i) (d.law i)
    ((rhs_smooth b d.smooth i).of_le (by simp))

theorem Loop.encode (d : Loop b z) :
    ∃ R : ℚ, 0<R ∧ Pure R (rows R) (value (samples b z)) := by
  obtain ⟨R,pos,A,B,C⟩ := rational_cap d.bounded
  have r : 0 < (R:ℝ) := by exact_mod_cast pos
  refine ⟨R,pos,Feasible.pure (trace_iff.mpr ?_)⟩
  constructor
  · rintro (i|⟨t,i⟩)
    · exact A i
    · exact (C i).1 t
  · exact (inv_le_comm₀ r d.pos).mpr B
  · intro s
    exact d.unit s
  · intro s i
    change z ((↑(s+1:ℚ)):ℝ) i = z s i
    rw [Rat.cast_add,Rat.cast_one,d.period s]
  · intro s t i
    exact (C i).2.1 s t
  · intro s t i
    exact (C i).2.2 s t

/-- No loss of solutions or spurious pure states at any complexity. -/
theorem characterizes (L : State Key) :
    (∃ R : ℚ, 0<R ∧ Pure R (rows R) L) ↔
      ∃ b z, Loop b z ∧ L=value (samples b z) := by
  constructor
  · rintro ⟨_,r,h⟩
    exact pure_decode r h
  · rintro ⟨b,z,d,rfl⟩
    exact d.encode

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Loop.smooth
#print axioms ClosedSimilarity.ShapeMoments.Loop.encode
#print axioms ClosedSimilarity.ShapeMoments.characterizes
