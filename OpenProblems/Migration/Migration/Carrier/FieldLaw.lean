import Migration.Carrier.TranslationLift

/-! # The weighted normal equation as a smooth scalar function of five complex inputs -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {X H : ℝ → ℝ → ℂ} {τ x : ℝ}

abbrev Fields := ℂ × ℂ × ℂ × ℂ × ℂ

def law (x : ℝ) (p : Fields) : ℝ :=
  let z := p.1
  let a := p.2.1
  let b := p.2.2.1
  let c := p.2.2.2.1
  let v := p.2.2.2.2
  transverse x (weight z * v - ((3*stress:ℝ):ℂ)*conj (a/z)) +
    rest x (a/z) (first z a b) (second z a b c)

def jac (x : ℝ) (p : Fields) : Fields →L[ℝ] ℝ := fderiv ℝ (law x) p

theorem law_smooth {p : ℝ × Fields} (u : p.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry law) p := by
  have l : ContDiffAt ℝ ∞ Prod.fst p := contDiffAt_fst
  have d : ContDiffAt ℝ ∞ Prod.snd p := contDiffAt_snd
  have z := d.fst
  have q := divC d.snd.fst z u
  have b := divC d.snd.snd.fst z u
  have c := divC d.snd.snd.snd.fst z u
  have j := b.sub (q.pow 2)
  have m := (c.sub (((contDiffAt_const (c := (3:ℂ))).mul q).mul b)).add
    ((contDiffAt_const (c := (2:ℂ))).mul (q.pow 3))
  have t := bar (T_smooth.contDiffAt.comp p l)
  have w := z.mul ((bar z).pow 2)
  have k₀ := k_smooth.contDiffAt.comp p l
  have r := realC q
  have i := imagC q
  have h := k₀.add i
  exact (imagC (t.mul ((w.mul d.snd.snd.snd.snd).sub
    (contDiffAt_const.mul (bar q))))).add
    ((((((imagC m).sub ((contDiffAt_const.mul r).mul (imagC j))).sub ((realC j).mul h)).add
      ((contDiffAt_const.mul (r.pow 2)).mul h)).add ((contDiffAt_const.mul k₀).mul (i.pow 2))).add
      ((i.pow 3).div_const _))

theorem jac_smooth {p : ℝ × Fields} (u : p.2.1 ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry jac) p :=
  partial_smooth (law_smooth u)

theorem law_d {p : Fields} (u : p.1 ≠ 0) (x : ℝ) : HasFDerivAt (law x) (jac x p) p := by
  have l : ContDiffAt ℝ ∞ (law x) p :=
    (law_smooth (p := (x,p)) u).comp p (contDiffAt_const.prodMk contDiffAt_id)
  exact (l.differentiableAt (by simp)).hasFDerivAt

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.law_smooth
#print axioms MigrationGeometry.Carrier.Modulation.jac_smooth
#print axioms MigrationGeometry.Carrier.Modulation.law_d
