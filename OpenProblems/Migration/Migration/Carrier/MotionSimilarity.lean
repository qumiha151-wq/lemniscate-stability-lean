import Migration.Carrier.ElasticClock

/-! # A single transformation of all slices and both endpoints of a smooth motion -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R : ℝ}
variable {F : ℝ → ℝ → ℂ} {P Q : (ℝ → ℂ) → ℝ → ℝ}
namespace Similarity
variable (S : Similarity)

theorem transform (h : Evolution P R F) (c : S.Covariant P Q) :
    Evolution Q (S.scale^4*R) (S.transport F) := by
  have p := pow_pos S.pos 4
  have i {t : ℝ} (a : t ∈ Icc 0 (S.scale^4*R)) : t/S.scale^4 ∈ Icc 0 R :=
    ⟨div_nonneg a.1 p.le,(div_le_iff₀' p).mpr a.2⟩
  refine ⟨mul_pos p h.pos,?_,fun _ t => S.per (h.per _ (i t)),
    fun _ t => S.regular (h.regular _ (i t)),S.clock h.law c⟩
  have d : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => F (z.1/S.scale^4) z.2) (strip (S.scale^4*R)) :=
    h.smooth.comp ((contDiffOn_fst.div_const _).prodMk contDiffOn_snd)
      (fun _ t => ⟨i t.1,mem_univ _⟩)
  exact contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_const.mul d))

theorem at_start (F : ℝ → ℝ → ℂ) : S.transport F 0 = S.curve (F 0) := by
  rw [transport,zero_div]

theorem at_end (F : ℝ → ℝ → ℂ) (R : ℝ) :
    S.transport F (S.scale^4*R) = S.curve (F R) := by
  rw [transport,mul_div_cancel_left₀ _ (pow_ne_zero _ S.pos.ne')]

theorem event (h : Evolution P R F) (c : S.Covariant P Q)
    (w : Window v r B a (F 0) (F R)) :
    Evolution Q (S.scale^4*R) (S.transport F) ∧
    Window (S.rot*v) (S.line v r) B (S.scale*a) (S.transport F 0)
      (S.transport F (S.scale^4*R)) := by
  refine ⟨S.transform h c,?_⟩
  rw [at_start,at_end]
  exact S.window w

end Similarity
end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Similarity.event
