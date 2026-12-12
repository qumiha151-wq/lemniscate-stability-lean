import LengthGrowth.ActualFlow.ShortRealization
import LengthGrowth.ActualFlow.ShortZeros
noncomputable section
open Real Set
namespace LengthGrowth.RotatingFront.Short
open Matching Tail

open Budget

theorem submesh {l n : ℕ} (hl : l ≤ n) {s : ℝ}
    (hs : s ∈ Icc (t l) (t (n+1))) :
    ∃ i, l ≤ i ∧ i ≤ n ∧ s ∈ Icc (t i) (t (i+1)) := by
  induction n,hl using Nat.le_induction with
  | base => exact ⟨l,le_rfl,le_rfl,hs⟩
  | succ n hn ih =>
    rcases le_total s (t (n+1)) with h | h
    · obtain ⟨i,hi,hj,hk⟩ := ih ⟨hs.1,h⟩
      exact ⟨i,hi,Nat.le_succ_of_le hj,hk⟩
    · exact ⟨n+1,Nat.le_succ_of_le hn,le_rfl,h,hs.2⟩

def SignTest (i : ℕ) (y : State) : Prop :=
  if i = 0 then y 1 < -2
  else if i < 10 then y 0 < -1/10
  else if i = 10 then 1 < y 1
  else 1/10 < y 0

namespace Certificate
variable (p : Certificate)

/-- One midpoint and signs on the pieces suffice. The derivative on
each crossing piece gives simplicity at the zeros. -/
theorem signed_profile
    (signs : ∀ i, i < 64 → ∀ s ∈ Icc (t i) (t (i+1)), SignTest i (p.Y s))
    (mid : 1/20 < p.Y (21/8) 0) :
    ∃ (a : Profile) (v : V2) (r : ℝ), ‖v‖ ≤ shot ∧
      profileState a 0 = p.init v ∧
      (∀ s ∈ Icc (0 : ℝ) 48, ‖profileState a s - p.Y s‖ ≤ 61/10^9) ∧
      (∀ s, 0 ≤ s → profileState a (-s) = flip (profileState a s)) ∧
      (∀ t, 0 ≤ t → ‖readout (profileState a (48+t))‖ ≤ tube * Real.exp (-t/5)) ∧
      5/2 < r ∧ r < 21/8 ∧
      ∀ s, (a.k s = 0 ↔ s = -r ∨ s = 0 ∨ s = r) ∧ (a.k s = 0 → a.p s ≠ 0) := by
  obtain ⟨a,v,hv,_,_,_,_,ha,hY,odd,tail⟩ := p.profile_exists
  have k (s : ℝ) (h : s ∈ Icc (0:ℝ) 48) : |a.k s - p.Y s 0| ≤ 61/10^9 :=
    (coord (profileState a s - p.Y s) 0).trans (hY s h)
  have d (s : ℝ) (h : s ∈ Icc (0:ℝ) 48) : |a.p s - p.Y s 1| ≤ 61/10^9 :=
    (coord (profileState a s - p.Y s) 1).trans (hY s h)
  have first (s : ℝ) (h : s ∈ Icc (0:ℝ) (1/4)) : a.p s < -1 := by
    have f := signs 0 (by decide) s (by norm_num [t,tick]; exact h)
    change p.Y s 1 < -2 at f
    linarith only [f,(abs_le.mp (d s ⟨h.1,by linarith [h.2]⟩)).2]
  have neg (s : ℝ) (h : s ∈ Icc (1/4:ℝ) (5/2)) : a.k s < 0 := by
    obtain ⟨i,l,u,hs⟩ := submesh (l:=1) (n:=9) (by decide)
      (s:=s) (by norm_num [t,tick]; exact h)
    have f := signs i (by omega) s hs
    rw [SignTest,if_neg (by omega),if_pos (by omega)] at f
    linarith only [f,(abs_le.mp (k s ⟨by linarith [h.1],by linarith [h.2]⟩)).2]
  have crossing (s : ℝ) (h : s ∈ Icc (5/2:ℝ) (11/4)) : 1/2 < a.p s := by
    have f := signs 10 (by decide) s (by norm_num [t,tick]; exact h)
    change 1 < p.Y s 1 at f
    linarith only [f,(abs_le.mp (d s ⟨by linarith [h.1],by linarith [h.2]⟩)).1]
  have midpoint : 0 < a.k (21/8) := by
    linarith only [mid,(abs_le.mp (k (21/8) (by constructor <;> norm_num))).1]
  have pos (s : ℝ) (h : s ∈ Icc (11/4:ℝ) 48) : 0 < a.k s := by
    obtain ⟨i,l,u,hs⟩ := submesh (l:=11) (n:=63) (by decide)
      (s:=s) (by norm_num [t,tick]; exact h)
    have f := signs i (by omega) s hs
    rw [SignTest,if_neg (by omega),if_neg (by omega),if_neg (by omega)] at f
    linarith only [f,(abs_le.mp (k s ⟨by linarith [h.1],h.2⟩)).1]
  obtain ⟨r,hr⟩ := three_zeros a odd tail first neg crossing midpoint pos
  exact ⟨a,v,r,hv,ha,hY,odd,tail,hr⟩

end Certificate

end LengthGrowth.RotatingFront.Short

#print axioms LengthGrowth.RotatingFront.Short.Certificate.signed_profile
