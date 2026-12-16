import PenalizedMigration.BasinArc
import PenalizedMigration.BasinScale

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Flow MaterialGauge

variable {γ y : ℝ → ℂ} {r δ : ℝ} {f : ℝ → ℝ}

theorem Loop.tangent_zero (p : Loop y) : tangent (y ∘ label y) 0 = tangent y 0 := by
  have eq : tangent (y ∘ label y) = tangent y ∘ label y := by
    rw [p.label_eq]
    exact (uniformMap p.still period_pos).tangent_eq (mem_univ (0:ℝ))
  rw [eq,Function.comp_apply,p.label_zero]

theorem Loop.profile_eq (p : Loop y) : profile y = curvatureJet (y ∘ label y) (scaleOf y) := by
  have k : curvature (y ∘ label y) = curvature y ∘ label y := by
    rw [p.label_eq]
    exact (uniformMap p.still period_pos).curvature_eq (mem_univ (0:ℝ))
  have z : force (y ∘ label y) = force y ∘ label y := by
    rw [p.label_eq]
    exact (uniformMap p.still period_pos).force_eq (mem_univ (0:ℝ))
  funext x
  have eq := congrFun z x
  simp only [Function.comp_apply,force,k,add_left_inj] at eq
  exact congrArg (fun w => (scaleOf y)^3 * w) eq.symm

/-- The comparison uses the original base point, length over 2π, initial
unit tangent, and one normalized curvature profile. -/
def Close (γ : ℝ → ℂ) (r δ : ℝ) (y : ℝ → ℂ) : Prop :=
  Loop y ∧ dist (y 0) (γ 0) < δ ∧ |scaleOf y-r| < δ ∧
    dist (tangent y 0) (tangent γ 0) < δ ∧
    energy (profile y - curvatureJet γ r) < δ^2

theorem Close.uniform (p : Close γ r δ y) : JetNear γ r δ (y ∘ label y) (scaleOf y) := by
  obtain ⟨a,b,c,d,e⟩ := p
  unfold JetNear
  rw [Function.comp_apply,a.label_zero,a.tangent_zero,←a.profile_eq]
  exact ⟨b,c,d,e⟩

def RadiusLaw (γ : ℝ → ℂ) (r δ : ℝ) : Prop :=
  ∀ y, Close γ r δ y → ∀ c lam : ℝ, 0<c → |lam*(c*scaleOf y)^2| < δ →
    Migrates (fun x => (c:ℂ)*y x) lam

def Penalties (γ : ℝ → ℂ) (r δ : ℝ) : Prop :=
  ∀ B : ℝ, 0≤B → ∃ s : ℝ, 0<s ∧
    ∀ y, Close γ r δ y → ∀ c lam : ℝ, 0<c → c<s → |lam| ≤ B →
      Migrates (fun x => (c:ℂ)*y x) lam

theorem Loop.restore (p : Loop y) {c lam : ℝ}
    (m : Migrates (fun x => (c:ℂ)*(y ∘ label y) x) lam) : Migrates (fun x => (c:ℂ)*y x) lam :=
  original (γ:=fun x => (c:ℂ)*y x) p.label_onto p.label_smooth p.label_positive p.label_shift m

/-- Intrinsic stability, with material coordinates at the initial time.
The shape set and the scale cutoff are uniform across each bounded
range of length penalties. -/
theorem geometric (c : Chart γ r f) (v : Stable γ r) :
    ∃ d : ℝ, 0<d ∧ RadiusLaw γ r d ∧ Penalties γ r d := by
  obtain ⟨e,pos,all⟩ := choose_lift v c
  obtain ⟨d,hd,le,q⟩ := jet_window c pos
  refine ⟨d,hd,?_,?_⟩
  · intro z p a lam ha hl
    obtain ⟨g,cg⟩ := p.1.chart
    exact p.1.restore (all _ _ _ (q _ _ _ cg p.uniform) a lam ha (hl.trans_le le))
  · intro B hB
    obtain ⟨s,hs,window⟩ := all.penalties pos B hB
    refine ⟨s,hs,?_⟩
    intro z p a lam ha small hl
    obtain ⟨g,cg⟩ := p.1.chart
    exact p.1.restore (window _ _ _ (q _ _ _ cg p.uniform) a lam ha small hl)

theorem RadiusLaw.free (m : RadiusLaw γ r δ) (pos : 0<δ) (p : Close γ r δ y) :
    Migrates y 0 := by
  simpa only [Complex.ofReal_one,one_mul] using m y p 1 0 one_pos (by simpa using pos)

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Loop.profile_eq
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.geometric
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.RadiusLaw.free
