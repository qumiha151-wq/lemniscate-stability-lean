import Migration.Carrier.Pulse.ReflectedPulse

/-! # Global spatial smoothness, parity and the exact middle equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Pulse

section
open WaveFlow WaveFlow.Slow WaveFlow.Slow.Diagonal Fold
namespace Family
variable (F : Family) {q l N t : ℝ}

theorem glue {f : ℝ → ℝ} (a : ∀ q, F.chart q → ContDiffAt ℝ ∞ f q)
    (e : ∀ q, angle q ∉ F.A.K → f q=0) : ContDiff ℝ ∞ f := by
  refine contDiff_iff_contDiffAt.mpr fun q => ?_
  by_cases i : angle q ∈ F.A.K
  · exact a q (F.chart_of_mem i)
  · exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      ((F.A.absent i).mono fun _ h => e _ h)

theorem y_smooth (a : |l|≤F.ε) (n : 1≤N) (t : ℝ) : ContDiff ℝ ∞ (F.y l N t) := by
  apply F.glue _ (fun _ i => (F.absent i l N t).1)
  intro q b
  have c := sample_smooth (F.S.Y_small.smooth _ (a.trans F.good.le) _
    (Patch.inverse n) _ (interior_subset b.2.1)) (N^2*t)
  exact (contDiffAt_const.mul (contDiff_sin.contDiffAt.mul c)).comp q (Fold.smooth b.1)

theorem V_smooth (a : |l|≤F.ε) (n : 1≤N) (t : ℝ) : ContDiff ℝ ∞ (F.V l N t) := by
  apply F.glue _ (fun _ i => (F.absent i l N t).2.1)
  intro q b
  exact (sample_smooth (F.S.V_small.smooth _ (a.trans F.good.le) _
    (Patch.inverse n) _ (interior_subset b.2.1)) (N^2*t)).comp q (Fold.smooth b.1)

theorem B_smooth (a : |l|≤F.ε) (n : 1≤N) (k : t≤0) : ContDiff ℝ ∞ (F.B l N t) := by
  apply F.glue _ (fun _ i => F.absent_B i l N t)
  intro q b
  have c := sample_smooth ((Patch.strain_small F.good.small).smooth _ a _
    (Patch.inverse n) _ (interior_subset b.2.1)) (N^2*t)
  apply (c.comp q (Fold.smooth b.1)).congr_of_eventuallyEq
  exact (F.near b).mono fun y e => F.B_eq a n k e

theorem z_smooth (a : |l|≤F.ε) (n : 1≤N) (t : ℝ) : ContDiff ℝ ∞ (F.z l N t) :=
  (contDiff_infty_iff_deriv.mp (F.y_smooth a n t)).2

theorem I_smooth (a : |l|≤F.ε) (n : 1≤N) (k : t≤0) : ContDiff ℝ ∞ (F.I l N t) :=
  (contDiff_const.add (F.V_smooth a n t)).mul
    (contDiff_infty_iff_deriv.mp ((contDiff_sin.pow 2).mul (F.B_smooth a n k))).2

theorem middle (a : |l|≤F.ε) (n : 1≤N) (k : t≤0) (q : ℝ) :
    HasDerivAt (fun x => sin x^2 * F.B l N t x)
      (F.I l N t q / (1+F.V l N t q)) q := by
  rw [I,mul_div_cancel_left₀ _ (F.V_pos a n k q).ne']
  exact (((contDiff_sin.pow 2).mul (F.B_smooth a n k)).differentiable (by simp) q).hasDerivAt

end Family

end

/-! ## Symmetry of the value fields and the derivative boundary conditions -/

section
open WaveFlow WaveFlow.Slow Fold

def Symmetry (f : ℝ → ℝ) : Prop := ∀ q, f (-q) = f q ∧ f (π-q) = f q
def OddReflection (f : ℝ → ℝ) : Prop := ∀ q, f (-q) = -f q ∧ f (π-q) = -f q

theorem Symmetry.fold (f : ℝ → ℝ) : Symmetry (f ∘ angle) :=
  fun q => by simp only [Function.comp_apply,Fold.even,Fold.mirror,and_self]

theorem Symmetry.period {f : ℝ → ℝ} (h : Symmetry f) : Function.Periodic f π := by
  intro q
  rw [show q+π = π-(-q) by ring,(h _).2,(h _).1]

theorem OddReflection.period {f : ℝ → ℝ} (h : OddReflection f) : Function.Periodic f π := by
  intro q
  rw [show q+π = π-(-q) by ring,(h _).2,(h _).1,neg_neg]

theorem Symmetry.derivative {f : ℝ → ℝ} (h : Symmetry f) (c : ContDiff ℝ ∞ f) :
    OddReflection (deriv f) := by
  have d := c.differentiable (by simp)
  intro q
  have k (a : ℝ) (e : ∀ y, f (a-y)=f y) : deriv f (a-q) = -deriv f q := by
    have b := (d (a-q)).hasDerivAt.comp q ((hasDerivAt_id' q).const_sub a)
    have w := b.unique ((d q).hasDerivAt.congr_of_eventuallyEq (Eventually.of_forall e))
    linarith
  exact ⟨by simpa using k 0 (fun y => by simpa using (h y).1),k π (fun y => (h y).2)⟩

theorem OddReflection.ends {f : ℝ → ℝ} (a : OddReflection f) :
    f 0=0 ∧ f (π/2)=0 ∧ f (-(π/2))=0 := by
  have i := (a 0).1
  have j := (a (π/2)).2
  rw [neg_zero] at i
  rw [show π-π/2 = π/2 by ring] at j
  exact ⟨by linarith,by linarith,by rw [(a _).1]; linarith⟩

namespace Family
variable (F : Family) {q l N t : ℝ}

theorem y_symm (l N t : ℝ) : Symmetry (F.y l N t) := Symmetry.fold _
theorem V_symm (l N t : ℝ) : Symmetry (F.V l N t) := Symmetry.fold _

theorem z_symm (a : |l|≤F.ε) (n : 1≤N) (t : ℝ) : OddReflection (F.z l N t) :=
  (F.y_symm _ _ _).derivative (F.y_smooth a n t)

theorem B_symm (a : |l|≤F.ε) (n : 1≤N) (t : ℝ) : Symmetry (F.B l N t) := by
  intro q
  have e := F.z_symm a n t q
  have f := F.V_symm l N t q
  simp only [B,Auxiliary.factorB,e.1,e.2,f.1,f.2,sin_neg,sin_pi_sub,neg_div,div_neg,
    neg_neg,neg_sq,and_self]

theorem I_symm (a : |l|≤F.ε) (n : 1≤N) (k : t≤0) : OddReflection (F.I l N t) := by
  have h : Symmetry (fun x => sin x^2 * F.B l N t x) := by
    intro q
    have e := F.B_symm a n t q
    simp only [sin_neg,neg_sq,sin_pi_sub,e.1,e.2,and_self]
  intro q
  have g := h.derivative ((contDiff_sin.pow 2).mul (F.B_smooth a n k)) q
  have i := F.V_symm l N t q
  simp only [I,i.1,i.2,g.1,g.2,mul_neg,and_self]

end Family

end

end Pulse

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Pulse.Family.y_smooth
#print axioms MigrationGeometry.Carrier.Pulse.Family.B_smooth
#print axioms MigrationGeometry.Carrier.Pulse.Family.I_smooth
#print axioms MigrationGeometry.Carrier.Pulse.Family.middle
#print axioms MigrationGeometry.Carrier.Pulse.Symmetry.derivative
#print axioms MigrationGeometry.Carrier.Pulse.OddReflection.ends
#print axioms MigrationGeometry.Carrier.Pulse.Family.B_symm
#print axioms MigrationGeometry.Carrier.Pulse.Family.I_symm
