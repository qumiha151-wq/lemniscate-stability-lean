import SolitonClassification.Mirror.LevelMatching

/-! # Necessary label pairs for an unparametrized similarity -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

open ShapeMoments.Shooting

def partner (N M : ℕ) (σ a : ℝ) :=
  ((-1:ℝ)^(oscillations M)*σ,axisValue (quarters N M) a)

theorem Packet.labels {p q : Journey} {σ τ a b B δ ε : ℝ} {N M : ℕ}
    (v : Packet σ a B δ ε N M p) (u : Packet τ b B δ ε N M q)
    (h : Axis a) (i : Axis b) (d : ε≤margin)
    (e : Related (range v.wind.actual.X) (range u.wind.actual.X)) :
    (τ,b)=(σ,a) ∨ (τ,b)=partner N M σ a := by
  have k := u.marks.first
  rcases match_marks v.wind u.wind v.primitive e with ⟨l,t⟩|⟨l,t⟩
  · rw [l] at k
    have y : τ*σ=1 := equal_sign (sign_product u.wind.sign v.wind.sign)
      (.inl rfl) t (by rw [one_mul];exact v.marks.start.1)
    have r : τ=σ := by linear_combination σ*y-τ*v.wind.sign.sq
    exact .inl (Prod.ext r (equal_axis i h d k v.marks.first))
  rw [l] at k
  have y : τ*σ=(-1:ℝ)^(oscillations M) :=
    equal_sign (sign_product u.wind.sign v.wind.sign) (power_sign _) t v.marks.opposite.1
  have r : τ=(-1:ℝ)^(oscillations M)*σ := by
    linear_combination σ*y-τ*v.wind.sign.sq
  exact .inr (Prod.ext r (equal_axis i (h.next _) d k v.marks.second))

theorem partner_ne {N M : ℕ} (c : Nat.Coprime N M) {σ a : ℝ} (h : Sign σ) (i : Axis a) :
    partner N M σ a≠(σ,a) := by
  intro e
  have y := (parity c).2.2.2.2
  rcases y with f|f
  · have o : axisValue (quarters N M) a=a := congrArg Prod.snd e
    rw [axisValue,Nat.odd_iff.mp f,if_neg (by decide : 1≠(0:ℕ)),one_div] at o
    exact i.distinct o
  have u : (-1:ℝ)^(oscillations M)*σ=σ := congrArg Prod.fst e
  rw [f.neg_one_pow,neg_one_mul] at u
  rcases h with rfl|rfl <;> norm_num at u

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Packet.labels
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.partner_ne
