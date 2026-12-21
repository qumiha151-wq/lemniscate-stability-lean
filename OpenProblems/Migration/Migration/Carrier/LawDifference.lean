import Migration.Carrier.DifferenceParts

/-! # The geometric law preserves a factored difference at nonzero speeds -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e x : E → ℝ} {K : Set E}
variable {f g : E → Fields}

theorem Expands.law (h : Expands e K f g) (d : ∀ p ∈ K, ContDiffAt ℝ ∞ x p)
    (u : ∀ p ∈ K, (f p).1 ≠ 0) (v : ∀ p ∈ K, (g p).1 ≠ 0) :
    Expands e K (fun p => Modulation.law (x p) (f p)) (fun p => Modulation.law (x p) (g p)) := by
  have z := h.fst
  have q := h.snd.fst.div z u v
  have b := h.snd.snd.fst.div z u v
  have c := h.snd.snd.snd.fst.div z u v
  have j := b.sub (q.pow 2)
  have m := (c.sub (((Expands.const e K (3:ℂ)).mul q).mul b)).add
    ((Expands.const e K (2:ℂ)).mul (q.pow 3))
  have t := Expands.fixed (K := K) (f := fun p => T (x p)) e
    fun p hp => T_smooth.contDiffAt.comp p (d p hp)
  have w := z.mul (z.bar.pow 2)
  exact (t.bar.mul ((w.mul h.snd.snd.snd.snd).sub
    ((Expands.const e K ((3*stress:ℝ):ℂ)).mul q.bar))).im.add (q.rest j m d)

theorem translated_d {z : Fields} (u : z.1 ≠ 0) (x : ℝ) :
    fderiv ℝ (fun h => law x (z+h)) 0 = jac x z := by
  have a : HasFDerivAt (fun q => z+q) (ContinuousLinearMap.id ℝ Fields) 0 :=
    (hasFDerivAt_id _).const_add z
  have b : HasFDerivAt (law x) (jac x z) (z+0) := by simpa using law_d u x
  exact (b.comp 0 a).fderiv

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Expands.law
#print axioms MigrationGeometry.Carrier.Modulation.translated_d
