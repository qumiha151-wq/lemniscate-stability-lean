import LengthGrowth.ActualFlow.GateMain

/-! A one-dimensional correction of the second initial datum. Its first
coordinate and its entire source component remain fixed. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

def magnitude (R : ℝ) (I : Input) := Real.sqrt R * ‖I.1‖ + ‖I.2‖

def adjust (I : Input) (s : ℝ) : Input := (I.1,I.2 + ((0:ℝ),s))

theorem magnitude_nonneg (R : ℝ) (I : Input) : 0 ≤ magnitude R I := by
  unfold magnitude
  positivity

theorem magnitude_adj (R : ℝ) (I : Input) (s : ℝ) :
    magnitude R (adjust I s) ≤ magnitude R I + |s| := by
  have he : ‖((0:ℝ),s)‖ = |s| := by simp [Prod.norm_def]
  change Real.sqrt R * ‖I.1‖ + ‖I.2 + ((0:ℝ),s)‖ ≤ _
  rw [magnitude,add_assoc,← he]
  exact add_le_add le_rfl (norm_add_le _ _)

theorem magnitude_sub (R : ℝ) (I J : Input) (s t : ℝ) :
    magnitude R (adjust I s - adjust J t) ≤ magnitude R (I-J) + |s-t| := by
  have he : adjust I s - adjust J t = adjust (I-J) (s-t) := by
    ext <;> simp [adjust]
    ring
  rw [he]
  exact magnitude_adj _ _ _

structure SmallError (R δ : ℝ) (E : Input → ℝ) : Prop where
  zero : E 0 = 0
  lip : ∀ I J, magnitude R I ≤ 2*δ → magnitude R J ≤ 2*δ →
    |E I - E J| ≤ (1/2)*magnitude R (I-J)

variable {R δ : ℝ} {E : Input → ℝ}

theorem SmallError.root (h : SmallError R δ E) (I : Input) (hi : magnitude R I ≤ δ) :
    ∃ s : ℝ, |s| ≤ magnitude R I ∧ s + E (adjust I s) = 0 := by
  let m := magnitude R I
  have hm : 0 ≤ m := magnitude_nonneg _ _
  have hδ : 0 ≤ δ := hm.trans hi
  have hb (s : ℝ) (hs : s ∈ Icc (-m) m) : magnitude R (adjust I s) ≤ 2*m :=
    (magnitude_adj _ _ _).trans (by rw [two_mul]; exact add_le_add le_rfl (abs_le.mpr hs))
  have hu (s : ℝ) (hs : s ∈ Icc (-m) m) : magnitude R (adjust I s) ≤ 2*δ :=
    (hb s hs).trans (by gcongr)
  have he (s : ℝ) (hs : s ∈ Icc (-m) m) : |E (adjust I s)| ≤ m := by
    have hl := h.lip _ 0 (hu s hs) (by simp [magnitude]; linarith)
    rw [sub_zero,h.zero,sub_zero] at hl
    linarith only [hl,hb s hs]
  let f := fun s : ℝ => E (adjust I s)
  have hc : ContinuousOn f (Icc (-m) m) := by
    apply LipschitzOnWith.continuousOn (K := 1)
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    simp only [NNReal.coe_one,one_mul,Real.dist_eq,f]
    have hm' := magnitude_sub R I I s t
    rw [sub_self,show magnitude R 0 = 0 by simp [magnitude],zero_add] at hm'
    linarith only [h.lip _ _ (hu s hs) (hu t ht),hm',abs_nonneg (s-t)]
  have hi' : -m ≤ m := by linarith
  have hz : (0:ℝ) ∈ Icc (-m + f (-m)) (m + f m) := by
    change -m + E (adjust I (-m)) ≤ 0 ∧ 0 ≤ m + E (adjust I m)
    constructor
    · linarith only [(abs_le.mp (he (-m) ⟨le_rfl,hi'⟩)).2]
    · linarith only [(abs_le.mp (he m ⟨hi',le_rfl⟩)).1]
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc hi' (continuousOn_id.add hc) hz
  exact ⟨s,abs_le.mpr hs,eq⟩

theorem SmallError.stability (h : SmallError R δ E) {I J : Input}
    (hi : magnitude R I ≤ δ) (hj : magnitude R J ≤ δ)
    {s t : ℝ} (hs : |s| ≤ magnitude R I) (ht : |t| ≤ magnitude R J)
    (es : s + E (adjust I s) = 0) (et : t + E (adjust J t) = 0) :
    |s-t| ≤ magnitude R (I-J) := by
  have e : |s-t| = |E (adjust I s) - E (adjust J t)| := by
    rw [show s-t = -(E (adjust I s) - E (adjust J t)) by linarith,abs_neg]
  have k := h.lip (adjust I s) (adjust J t) ((magnitude_adj _ _ _).trans (by linarith))
    ((magnitude_adj _ _ _).trans (by linarith))
  linarith only [e,k,magnitude_sub R I J s t]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.SmallError.root
#print axioms LengthGrowth.RotatingFront.Rows.Join.SmallError.stability
