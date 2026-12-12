import LengthGrowth.ActualFlow.ReadWhole

/-! The actual reduced source has a jointly measurable representative
on the full moving domain. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}
variable {D J F T : ℝ}

namespace ReadFamily

variable (S : ReadFamily a R D η K M N J ρ F T)
variable {g j : Forcing} {t : ℝ}

theorem one (g : Forcing) : ReadOne (S.u g) := by
  have m := S.init.modes
  have he (t : ℝ) : deriv (S.u g t) = S.ux g t :=
    funext fun x => (S.init.P.path_deriv m g t x).deriv
  refine ⟨S.init.P.path_cont m g 0,?_,fun t x =>
    (S.init.P.path_deriv m g t x).differentiableAt⟩
  simp only [he]
  exact S.init.P.path_cont m g 1

def jetSource (g : Forcing) (t x : ℝ) :=
  readSource a (lengthAt R a.w t) (S.offset g t) (S.u g t) x (S.init.P.pathJet g t 4 x)

theorem source_meas (g : Forcing) (hg : readBall a R D η K M N J ρ g) :
    ∃ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) ∧
      ∀ᵐ t ∂half, S.source g t =ᵐ[endMeasure (lengthAt R a.w t)] f t := by
  have hb := S.law hg
  have h := readSource_meas (L := lengthAt R a.w) (b := S.offset g) (u := S.u g)
    (v := fun t x => S.init.P.pathJet g t 4 x) a (length_cont R a.w) S.domain.ready.long
    hb.cont hb.small (S.one g) ((S.spatial g).field 4)
  refine ⟨fun t x => readSource a (lengthAt R a.w t) (S.offset g t) (S.u g t) x
    (S.init.P.pathJet g t 4 x),h,?_⟩
  filter_upwards [S.init.P.pathJet_identify S.init.modes S.domain.long
    S.domain.ready.speed.le g] with t ht
  have hL : 1 ≤ lengthAt R a.w t := by linarith [S.domain.ready.long t]
  filter_upwards [ht] with x hx
  change scaleSource a (lengthAt R a.w t) (S.offset g t) (S.u g t) x =
    readSource a (lengthAt R a.w t) (S.offset g t) (S.u g t) x (S.init.P.pathJet g t 4 x)
  have e : S.init.P.pathJet g t 4 x = iteratedDeriv 4 (S.u g t) x := hx 4
  rw [e,readSource_eq a hL (hb.small t)]

end ReadFamily

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.source_meas
