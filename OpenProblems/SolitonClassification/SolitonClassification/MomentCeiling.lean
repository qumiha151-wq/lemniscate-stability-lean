import SolitonClassification.MomentJetBounds

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

theorem cast_ceiling (M : ℚ) : ((ceiling M:ℚ):ℝ) = ceiling (M:ℝ) := by
  unfold ceiling jetCap slopeCap width allowance swing amplitude
  push_cast
  rfl

theorem ceiling_pos {M : ℝ} (a : 0<M) : 0<ceiling M := by
  have t := (width_bounds a).1
  have d := zero_lt_one.trans_le t
  exact mul_pos (d.trans_le (jet_big t).1) (pow_pos d 2)

namespace Marked

variable {m : Marked} {T : ℝ}

theorem Small.space_sample (h : m.Small T) (i : Slot) :
    SampleBounds (fun r => m.travel r i) (fun r => rhs m.data (m.travel r) i)
      (jetCap T*T^2) := by
  have d := zero_lt_one.trans_le h.one
  have u := (jet_big h.one).1
  have j := d.trans_le u
  have p := m.curve.period_pos
  have q : jetCap T ≤ jetCap T*T := le_mul_of_one_le_right j.le h.one
  have r : jetCap T*T ≤ jetCap T*T^2 := by
    rw [sq,←mul_assoc]
    exact le_mul_of_one_le_right (by positivity) h.one
  have e : ∀ s, |rhs m.data (m.travel s) i| ≤ jetCap T*T^2 := by
    intro s
    rw [m.travel_rate,abs_mul,abs_of_pos p]
    exact (mul_le_mul (h.first_bound _ i) h.period p.le j.le).trans r
  refine ⟨fun s => (h.physical _ i).trans (u.trans (q.trans r)),diff_control (m.loop.law i) e,
    quadratic_control (m.loop.law i) (by positivity) (diff_control (m.rate_change i) ?_)⟩
  intro t
  rw [abs_mul,abs_mul,abs_of_pos p,sq,←mul_assoc]
  exact mul_le_mul (mul_le_mul (h.accel_bound _ i) h.period p.le j.le)
    h.period p.le (by positivity)

/-- The radius is a fixed rational polynomial in a length bound.
No other parameter enters it. -/
theorem prescribed (h : m.Anchored) (c : m.Reduced)
    {M : ℚ} (hl : m.curve.period≤(M:ℝ)) :
    Feasible (ceiling M) (rows (ceiling M)) m.coordinates := by
  have sm := size_of_length h c hl
  have x := sm.space_sample
  have d := zero_lt_one.trans_le sm.one
  have g := (jet_big sm.one).1
  have b : jetCap (width (M:ℝ)) ≤ ceiling (M:ℝ) :=
    le_mul_of_one_le_right (d.trans_le g).le (one_le_pow₀ sm.one)
  apply trace_iff.mpr
  constructor <;> try rw [cast_ceiling]
  · rintro (i|⟨t,i⟩)
    · exact (sm.data_bound i).trans b
    · exact (x i).1 t
  · exact (inv_le_comm₀ (ceiling_pos (m.curve.period_pos.trans_le hl)) m.curve.period_pos).mpr
      (sm.recip.trans (g.trans b))
  · intro s
    exact m.loop.unit s
  · intro s i
    change m.travel ((↑(s+1:ℚ)):ℝ) i = m.travel s i
    rw [Rat.cast_add,Rat.cast_one,m.loop.period s]
  · intro s t i
    exact (x i).2.1 s t
  · intro s t i
    exact (x i).2.2 s t

end Marked

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.cast_ceiling
#print axioms ClosedSimilarity.ShapeMoments.ceiling_pos
#print axioms ClosedSimilarity.ShapeMoments.Marked.prescribed
