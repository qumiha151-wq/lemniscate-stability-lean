import LengthGrowth.ActualFlow.ReadTestCore
import LengthGrowth.ActualFlow.ReadClock
import LengthGrowth.ActualFlow.ReadBell
import LengthGrowth.ActualFlow.ReadDot
import LengthGrowth.ActualFlow.ReadCompatibility

/-! Scope of the current result. The spatial bounds are an explicit
hypothesis. The scalar limit concerns the length model of the weak
solution, without identifying it with an evolving immersion. -/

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

def model (g : Forcing) (δ t : ℝ) :=
  4 * (δ + 2*t)^((1:ℝ)/4) *
    actualQuarter a R (S.offset g) (Real.log (δ + 2*t)/2)

theorem model_limit (hg : readBall a R D η K M N J ρ g) (δ : ℝ) :
    Tendsto (fun t : ℝ => S.model g δ t / (t^((1:ℝ)/4) * Real.log t)) atTop
      (𝓝 (2 * (2:ℝ)^((1:ℝ)/4) * a.w)) :=
  read_clock δ ((S.path hg).limit S.domain.ready S.domain.weight (S.nonneg g) (S.enters hg)).1

theorem weak_outcome (ha : Matching.Front a) (hw : 0 < a.w) (hD : 0 < D)
    (hη : 0 < η) (K M N J ρ F T : ℝ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ R : ℝ in atTop, ∀ S : ReadFamily a R D η K M N J ρ F T, S.restBounds A →
      ∃! g : Forcing, S.solves (1/R) g ∧
        (∀ t, 0 < t → HasDerivAt (actualQuarter a R (S.offset g))
          (-driftEnd a (lengthAt R a.w t) (S.offset g t) (S.u g t)) t) ∧
        (∀ T' : ℝ, 0 < T' → IntegrableOn
          (fun t => (endNorm (lengthAt R a.w t) (S.q g t))^2) (Ioc (0:ℝ) T')) ∧
        (∀ i : Fin 5, Integrable (fun t => (Real.exp (η*t) *
          endNorm (lengthAt R a.w t) (S.init.P.pathJet g t i))^2) half) ∧
        ∀ δ : ℝ, Tendsto (fun t : ℝ => S.model g δ t / (t^((1:ℝ)/4) * Real.log t)) atTop
          (𝓝 (2 * (2:ℝ)^((1:ℝ)/4) * a.w)) := by
  filter_upwards [slice_test ha hw hD hη K M N J ρ F T hA] with R h S hS
  obtain ⟨g,hg,hu⟩ := h S hS
  have hb : readBall a R D η K M N J ρ g := hg.2.2.1
  exact ⟨g,⟨hg,fun _ ht => S.quarter_derivative hb ht,S.dot_local g,
    fun i => (S.init.P.pathJet_energy (S.domain.bounds S.init.modes) g
      (S.domain.small hb) i).1,S.model_limit hb⟩,fun j hj => hu j hj.1⟩

end ReadFamily

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.weak_outcome
