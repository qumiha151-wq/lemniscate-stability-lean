import SolitonClassification.Ray.RadialShooting

/-! # Attaining the exit data and a prescribed small middle angle simultaneously -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

open Cube
namespace Bench

variable {L a m q : ℝ} (b : Bench L a m q)
include b

theorem prescribe :
    ∃ δ H : ℝ, 0 < δ ∧ 2*L ≤ H ∧ ∀ R ≥ H, ∀ β : ℝ, |β| ≤ δ →
      ∃ c d, |c| ≤ a ∧ |d| ≤ a/1000 ∧ Mark (family c d) L R q ∧
        (family c d).θ ((R/2)^3) = β := by
  obtain ⟨δ,H,p,w,s⟩ := b.launch.middle b.scale
  refine ⟨δ,max H (limitTime L a q + 1),p,w.trans (le_max_left _ _),?_⟩
  intro R hr β hb
  obtain ⟨h,j⟩ := max_le_iff.mp hr
  let l : Space Bool := fun i => if i then -(a/1000) else -a
  let r : Space Bool := fun i => if i then a/1000 else a
  let c : Space Bool → ℝ := fun t => t false
  let d : Space Bool → ℝ := fun t => t true
  let f : Space Bool → Space Bool := fun t _ => β - (family (c t) (d t)).θ ((R/2)^3)
  have ord : l ≤ r := by
    intro i
    cases i <;> simp [l,r] <;> linarith [b.launch.pos]
  have k (t) (e : t ∈ Icc l r) : |c t| ≤ a ∧ |d t| ≤ a/1000 :=
    ⟨abs_le.mpr ⟨e.1 false,e.2 false⟩,abs_le.mpr ⟨e.1 true,e.2 true⟩⟩
  have cc : Continuous c := continuous_apply _
  have cd : Continuous d := continuous_apply _
  have n (t) (e : t ∈ marked c d (fun _ => R) (Icc l r) L q) :=
    s R h _ (b.launch.box _ _ (k t e.1).1 (k t e.1).2) e.2.toStrip
  obtain ⟨t,y,g⟩ := b.shoot ord false cc cd (continuous_const (y := R))
    (fun t e => ⟨(k t e).1,(k t e).2,by linarith [b.base],by linarith⟩)
    (fun _ _ g => g) (fun _ _ g => g) f
    (fun _ _ => (continuous_const.sub (angleC cc cd continuous_const)).continuousOn)
    (by
      intro t i u ne low
      cases u with
      | false => exact False.elim (ne rfl)
      | true =>
        have e : d t = -(a/1000) := low
        have a1 := n t i (-1) (by norm_num) (by rw [initial_F,e];ring)
        unfold f
        linarith only [a1,(abs_le.mp hb).2])
    (by
      intro t i u ne high
      cases u with
      | false => exact False.elim (ne rfl)
      | true =>
        have e : d t = a/1000 := high
        have a1 := n t i 1 (by norm_num) (by rw [initial_F,e,one_mul])
        unfold f
        linarith only [a1,(abs_le.mp hb).1])
  exact ⟨c t,d t,(k t y.1).1,(k t y.1).2,y.2,(sub_eq_zero.mp (g true (by decide))).symm⟩

end Bench

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Bench.prescribe
