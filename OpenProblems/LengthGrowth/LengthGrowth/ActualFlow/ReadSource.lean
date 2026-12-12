import LengthGrowth.ActualFlow.ReadWeak
import LengthGrowth.ActualFlow.ReadIdentify
import LengthGrowth.ActualFlow.ReadSeed

/-! A residual identity for arbitrary inputs, followed by its use for
the actual first iterate. The spatial operator here uses iteratedDeriv.
The time component is specified by the compact-test identity. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}
variable {D J F T : ℝ}


def readMatches (R ω η : ℝ) (g : Forcing) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂half, ∀ᵐ x ∂endMeasure (lengthAt R ω t), (g t x).re = Real.exp (η*t) * f t x

def readPDE (a : Profile) (R : ℝ) (u q f : ℝ → ℝ → ℝ) : Prop :=
  unweighted R a.w u q ∧
  ∀ᵐ t ∂half, ∀ᵐ x ∂endMeasure (lengthAt R a.w t),
    q t x - referenceOp a (lengthAt R a.w t) (u t) x = f t x

namespace ReadFamily

variable (S : ReadFamily a R D η K M N J ρ F T)

def q (g : Forcing) := S.init.P.dot g

def source (g : Forcing) (t x : ℝ) :=
  scaleSource a (lengthAt R a.w t) (S.offset g t) (S.u g t) x

theorem spatial (g : Forcing) :
    ReadSolution R a.w (S.init.P.pathJet g) (S.q g) :=
  S.init.P.read_solution S.init.modes S.domain.long S.domain.ready.speed.le g

theorem initial {g : Forcing} (hg : readBall a R D η K M N J ρ g) :
    let k := truncated a R + S.u g 0
    ContDiff ℝ 1 k ∧ k =ᵐ[endMeasure R] S.init.P.initialK g ∧
    (∫ x in (0:ℝ)..R, k x) = (∫ x in (0:ℝ)..R, truncated a R x) ∧
    position R k = 0 ∧ Nonempty (InitialLoop R k) :=
  S.init.P.path_initial S.init.modes S.domain.long S.domain.ready.speed.le g
    (S.domain.small hg)

theorem weak_iff (ha : Matching.Front a) (g : Forcing) (f : ℝ → ℝ → ℝ) :
    readPDE a R (S.u g) (S.q g) f ↔ readMatches R a.w η g f := by
  have he := S.init.P.reference_equation S.init.modes ha S.domain.long
    S.domain.ready.speed.le g
  constructor
  · intro h
    filter_upwards [he,h.2] with t ht hf
    filter_upwards [ht,hf] with x hx hy
    exact hx.symm.trans (congrArg (Real.exp (η*t) * ·) hy)
  intro h
  refine ⟨(S.spatial g).weak,?_⟩
  filter_upwards [he,h] with t ht hf
  filter_upwards [ht,hf] with x hx hy
  exact mul_left_cancel₀ (Real.exp_pos (η*t)).ne' (hx.trans hy)

theorem seed_pde (ha : Matching.Front a) :
    readPDE a R (S.u S.init.g) (S.q S.init.g)
      (fun t x => scaleSource a (lengthAt R a.w t) 0 0 x) := by
  apply (S.weak_iff ha _ _).mpr
  filter_upwards [S.init.load] with t ht
  have hs : endMeasure (lengthAt R a.w t) ≤ half :=
    Measure.restrict_mono (fun _ hx => hx.1) le_rfl
  filter_upwards [ae_mono hs ht] with x hx
  rw [hx]
  rfl

theorem nonlinear_iff (ha : Matching.Front a) (g : Forcing) :
    readPDE a R (S.u g) (S.q g) (S.source g) ↔ readMatches R a.w η g (S.source g) :=
  S.weak_iff ha g _

end ReadFamily

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.initial
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.seed_pde
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.nonlinear_iff
