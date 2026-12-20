import SolitonClassification.Ray.SmallPrimitive

/-! # Short-time detection of curvature through the squared normal support -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

/-- Dimensionless data on one short interval. No periodicity or phase variable. -/
structure Swing (k v p q : ℝ → ℝ) : Prop where
  dk : ∀ t ∈ Icc 0 1, HasDerivAt k (v t) t
  dp : ∀ t ∈ Icc 0 1, HasDerivAt p (-k t*q t) t
  radius : ∀ t ∈ Icc 0 1, 1/4 ≤ p t ^ 2 + q t ^ 2
  acceleration : SlopeCap v 1
  normal : SlopeCap (fun t => -k t*q t) 1
  square : SlopeCap (fun t => p t ^ 2) 1

theorem SlopeCap.cut {f : ℝ → ℝ} {a b : ℝ} (h : SlopeCap f b) (w : a ≤ b) : SlopeCap f a :=
  fun t i => h t ⟨i.1,i.2.trans w⟩

theorem observation {ε : ℝ} (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ k v p q g : ℝ → ℝ, Swing k v p q →
      Above g (fun t => p t ^ 2) 1 →
      (ε < |k 0| ∨ ε < |v 0|) → η ≤ g 1 - g 0 := by
  obtain ⟨b,u,r⟩ := probe (by norm_num : (0:ℝ) < 1/2) e
  have h := lt_min e u
  obtain ⟨c,w,m⟩ := probe (by norm_num : (1:ℝ)/2 < 3/4)
    (div_pos h (by norm_num : (0:ℝ)<4))
  obtain ⟨η,z,s⟩ := square_capture (lt_min w (by norm_num : (0:ℝ) < 1/4))
  refine ⟨η,z,?_⟩
  intro k v p q g laws d active
  by_contra! small
  have y := s _ _ laws.square d small.le
  have f := m _ _ (laws.normal.cut (by norm_num))
    (fun t i => laws.dp t ⟨i.1,by linarith [i.2]⟩)
    (fun t i => (y t i).trans (min_le_left _ _))
  have j (t) (i : t ∈ Icc (0:ℝ) (1/2)) : |k t| ≤ min ε b := by
    have a := (y t ⟨i.1,by linarith [i.2]⟩).trans (min_le_right _ _)
    have qq : 1/4 ≤ |q t| := by
      by_contra! l
      have a1 := pow_le_pow_left₀ (abs_nonneg _) a 2
      have a2 := pow_le_pow_left₀ (abs_nonneg _) l.le 2
      rw [sq_abs] at a1 a2
      linarith only [a1,a2,laws.radius t ⟨i.1,by linarith [i.2]⟩]
    have i1 := f t i
    rw [abs_mul,abs_neg] at i1
    linarith only [i1,mul_le_mul_of_nonneg_left qq (abs_nonneg (k t))]
  have l := r _ _ (laws.acceleration.cut (by norm_num))
    (fun t i => laws.dk t ⟨i.1,by linarith [i.2]⟩)
    (fun t i => (j t i).trans (min_le_right _ _)) 0 ⟨le_rfl,le_rfl⟩
  exact active.elim (fun t => t.not_ge ((j 0 (by simp)).trans (min_le_left _ _)))
    (fun t => t.not_ge l)

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.observation
