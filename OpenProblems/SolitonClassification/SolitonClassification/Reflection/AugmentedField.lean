import SolitonClassification.Reflection.PhaseDomain

/-! # One field for the four physical variables and the exact second-order observable -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

def signal (x y ψ : ℝ) : Wave :=
  sin (2*ψ) • secondRe x y+cos (2*ψ) • secondIm x y

def forcing (z : State) : Waves :=
  let x := z.1.1
  let y := z.1.2
  let w := z.2.1.1
  let ψ := z.2.1.2
  ((X₁ x y,X₂ x y),((-w) • W x y,(1/2:ℝ) • B₂ x y),w⁻¹ • signal x y ψ)

def weigh (a : Wave) (v : Waves) : Waves :=
  ((a*v.1.1,a*v.1.2),(a*v.2.1.1,a*v.2.1.2),a*v.2.2)

def field (v : Input) := weigh (clock v) (forcing v.2)

theorem signal_cd : ContDiff ℝ ∞ (fun v : State => signal v.1.1 v.1.2 v.2.1.2) := by
  have h (q : Quad) : ContDiff ℝ ∞ (fun z : State => residual q z.1.1 z.1.2) := by
    unfold residual X₁ X₂ Quad.dx Quad.dy Quad.val fast R W L
    fun_prop
  have f : ContDiff ℝ ∞ (fun z : State => secondRe z.1.1 z.1.2) :=
    (h _).sub (by unfold B₂ R L Quad.val;fun_prop)
  have g : ContDiff ℝ ∞ (fun z : State => secondIm z.1.1 z.1.2) :=
    (h _).add (by unfold B₂ R L Quad.val;fun_prop)
  have w : ContDiff ℝ ∞ (fun v : State => 2*v.2.1.2) := by fun_prop
  exact (w.sin.smul f).add (w.cos.smul g)

theorem forcing_cd {z : State} (i : 0<z.2.1.1) : ContDiffAt ℝ ∞ forcing z := by
  have s := signal_cd.contDiffAt (x:=z)
  have w : ContDiffAt ℝ ∞ (fun v : State => v.2.1.1) z := by fun_prop
  have a : ContDiff ℝ ∞ (fun v : State => (X₁ v.1.1 v.1.2,X₂ v.1.1 v.1.2)) := by
    unfold X₁ X₂ R W L;fun_prop
  have b : ContDiff ℝ ∞ (fun v : State => ((-v.2.1.1) • W v.1.1 v.1.2,
      (1/2:ℝ) • B₂ v.1.1 v.1.2)) := by
    unfold W B₂ R L;fun_prop
  exact a.contDiffAt.prodMk (b.contDiffAt.prodMk ((w.inv i.ne').smul s))

theorem field_cd : ContDiffOn ℝ ∞ field region := by
  have t : ContDiff ℝ ∞ (fun p : Wave × Waves => weigh p.1 p.2) := by
    unfold weigh;fun_prop
  intro p h
  have f := (forcing_cd h.1).comp p (contDiffAt_snd (p:=p))
  exact (t.contDiffAt.comp p ((clock_cd.contDiffAt
    (region_open.mem_nhds h)).prodMk f)).contDiffWithinAt

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.field_cd
