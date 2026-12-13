import Migration.LabelRaw
import Migration.LabelPanel

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace Panel
open Evolution

variable (P : Panel)
def Y := rawCurve P.f P.ρ P.b

def loadMass (s : ℝ) := rawMass P.f P.ρ P.b (deriv P.t s) s

/-- Smooth extensions are used only to construct the family of true solutions. -/
structure Preparation where
  χ : ℝ → ℝ
  r : ℝ → ℝ
  L : ℝ → ℝ → ℝ
  B : Members
  A : ℝ → ℝ → ℝ → ℝ
  smooth : ContDiff ℝ ∞ χ
  local_id : ∀ s ∈ Icc 0 P.S, χ =ᶠ[𝓝 s] id
  pos : ∀ s, 0 < s → 0 < P.t (χ s)
  data : Frame (P.Y ∘ χ) (P.ρ ∘ χ) (centreDir (P.f ∘ χ)) (P.f ∘ χ) r L
  flows : FromLaunch (fun a => P.Y (χ a) ∘ L a) r (liftedPhase (centreDir (P.f ∘ χ))
    (P.f ∘ χ) L) B A

theorem prepare : Nonempty P.Preparation := by
  obtain ⟨χ,sm,small,pr,pt,eq⟩ := P.extend
  obtain ⟨sg,sy,_,py,vel⟩ := raw_properties P.sf P.sr P.sb P.pf
  have h : ProjectedFamily (P.Y ∘ χ) (P.ρ ∘ χ) (centreDir (P.f ∘ χ)) (P.f ∘ χ) :=
    ⟨sy.comp ((sm.comp contDiff_fst).prodMk contDiff_snd),P.sr.comp sm,sg.comp sm,
      P.sf.comp ((sm.comp contDiff_fst).prodMk contDiff_snd),pr,small,fun s => P.pf (χ s),
      fun s => py (χ s),fun s => vel (χ s)⟩
  obtain ⟨r,L,p⟩ := h.frame
  obtain ⟨B,A,b⟩ := p.launch
  exact ⟨χ,r,L,B,A,sm,eq,pt,p,b⟩

def run := Classical.choice P.prepare
def orbit (s : ℝ) := (P.run.B s).position
def seen (s : ℝ) := P.orbit s (P.t s)

theorem same {a : ℝ} (ha : a ∈ Icc 0 P.S) : P.run.χ a = a :=
  (P.run.local_id a ha).eq_of_nhds

theorem mass {a : ℝ} (ha : a ∈ Icc 0 P.S) :
    defectMass (fun s => P.Y (P.run.χ s) ∘ P.run.L s) (deriv (P.t ∘ P.run.χ) a) a =
    P.loadMass a := by
  have et : P.t ∘ P.run.χ =ᶠ[𝓝 a] P.t :=
    (P.run.local_id a ha).mono fun _ h => congrArg P.t h
  refine (P.run.data.mass_eq a _).trans ?_
  rw [et.deriv_eq,loadMass,← raw_defect P.sf P.sr P.sb P.pf (P.hr a ha)
    (P.small a ha)]
  unfold defectMass
  apply intervalIntegral.integral_congr
  intro x _
  have ex : (fun s => P.Y (P.run.χ s) x) =ᶠ[𝓝 a] (fun s => P.Y s x) :=
    (P.run.local_id a ha).mono fun _ h => congrArg (fun v => P.Y v x) h
  simp only [defect,Function.comp_apply,ex.deriv_eq,P.same ha]
  rfl

theorem launch_position {a : ℝ} (ha : a ∈ Icc 0 P.S) :
    P.orbit a 0 = P.Y a ∘ P.run.L a := by
  unfold orbit
  rw [((P.run.flows.orbits a).motion 1 zero_lt_one).2.1,P.same ha]

end Panel

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.prepare
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.same
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.mass
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.launch_position
