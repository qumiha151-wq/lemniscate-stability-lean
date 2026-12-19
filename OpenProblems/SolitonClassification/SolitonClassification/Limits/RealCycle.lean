import SolitonClassification.Limits.ProfileRoots

/-! # Physical statement of a primitive rational return, independently of phase coordinates -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

structure RealCycle (p : Profile) (n : ℕ) (m : ℤ) : Prop where
  pure : p.a=1 ∧ p.b=0
  two : p.TwoRoots
  simple : ∀ s, p.c.k s=0 → p.c.v s≠0
  period : Function.Periodic p.X p.c.period
  first : ∀ x, 0<x → Function.Periodic p.X x → p.c.period≤x
  angle : (∫ t in (0:ℝ)..p.c.period, p.c.k t)=m*(2*π)
  counts : ∀ s, (Ico s (s+p.c.period) ∩ crossings p.c.k).ncard=2*n
  support : ∃ u, p.SupportLap u ∧ p.c.period=n*(p.A*u) ∧
    (∀ v, p.SupportLap v → u≤v) ∧ n*p.totalTurn u=m*(2*π)

namespace ArcData
variable (r : ArcData)

theorem profile_X {n : ℕ} (i : 0<n) (j : spin (n*r.turn)=1) :
    (r.profile i j).X=r.curve := by
  funext t
  exact Complex.re_add_im _

theorem minimal_lap {n : ℕ} (i : 0<n) (j : spin (n*r.turn)=1) (v : ℝ)
    (a : (r.profile i j).SupportLap v) : r.length/(r.profile i j).A≤v := by
  have d := (r.profile i j).Ap
  obtain ⟨m,k,e⟩ := r.primitive (mul_pos d a.positive) a.k
  rw [div_le_iff₀ d,mul_comm v,e]
  exact le_mul_of_one_le_left r.length_pos.le (by exact_mod_cast k)

theorem lap_turn {n : ℕ} (i : 0<n) (j : spin (n*r.turn)=1) :
    (r.profile i j).totalTurn (r.length/(r.profile i j).A)=r.turn := by
  rw [Profile.totalTurn,mul_div_cancel₀ _ (r.profile i j).Ap.ne']
  simpa only [Nat.cast_one,one_mul] using! r.total 1

end ArcData

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.ArcData.minimal_lap
#print axioms ClosedSimilarity.Limits.Branch.ArcData.lap_turn
