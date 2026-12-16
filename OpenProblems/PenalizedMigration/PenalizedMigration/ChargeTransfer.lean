import PenalizedMigration.ChargePhysical
import PenalizedMigration.ChargeScaling

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngularReality AngleRecovery
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Parametric GeometricRate

variable {h : ℝ} {n : ℕ} {θ : ℝ → ℝ → ℝ}
  {A : ℝ → ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ}

/-- The initial parametrization is kept, up to the stated homothety.
The observation time lies in the interior of the classical interval. -/
def Reaches (γ : ℝ → ℂ) (c lam : ℝ) : Prop :=
  ∃ T X, Physical T lam X ∧ (∀ x, X 0 x = (c:ℂ)*γ x) ∧
    (∀ x, 0 < (X 0 x).im) ∧ ∃ t ∈ Ioo 0 T, ∀ x, (X t x).im < 0

variable {γ : ℝ → ℂ} {r : ℝ}

/-- A geometric stability statement. There is one open interval of admissible
dimensionless parameters for the given free solution. Neither the spatial
scale nor the penalty must be fixed in advance. -/
theorem transfer (hh : 0<h) (p : PhasePath h θ) (hr : 0<r)
    (pg : Function.Periodic γ period)
    (v : ∀ x, HasDerivAt γ ((r:ℂ)*direction (θ 0 x)) x)
    (high : ∀ x, 0 < (γ x).im)
    (low : ∀ x, (nativeX (γ 0) r θ h x).im < 0) :
    ∃ ε : ℝ, 0<ε ∧ ∀ c lam : ℝ, 0<c → |lam*(c*r)^2| < ε → Reaches γ c lam := by
  obtain ⟨A,M,q⟩ := deform hh p
  have closed (a : ℝ) : Function.Periodic (plane (γ 0) r (A a) (M a) 0) period := by
    rw [same_start q r a v]
    exact pg
  have e := robust q hh (γ 0) r closed low
  obtain ⟨ε,hε,B⟩ := Metric.mem_nhds_iff.mp e
  refine ⟨ε,hε,?_⟩
  intro c lam hc hd
  let a := lam*(c*r)^2
  have ha : a ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact hd
  have m : M a 0 = a := (B ha).1
  let Y := plane ((c:ℂ)*γ 0) (c*r) (A a) (M a)
  have start (x : ℝ) : Y 0 x = (c:ℂ)*γ x := by
    unfold Y
    rw [dilate,same_start q r a v]
  have pc : Function.Periodic (Y 0) period := by
    intro x
    rw [start,start,pg x]
  obtain ⟨T,X,l,d,s,f,_⟩ := physical_lift q hh ((c:ℂ)*γ 0) (mul_pos hc hr) a pc
  have eq : M a 0 / (c*r)^2 = lam := by
    rw [m]
    exact mul_div_cancel_right₀ _ (sq_pos_of_pos (mul_pos hc hr)).ne'
  rw [eq] at d
  refine ⟨T,X,d,fun x => (congrFun s x).trans (start x),?_,?_⟩
  · intro x
    rw [(congrFun s x).trans (start x),Complex.im_ofReal_mul]
    exact mul_pos hc (high x)
  · apply earlier d.pos d.cont (fun t ht => (d.slices t ht).1)
    intro x
    rw [f,Function.comp_apply,dilate,Complex.im_ofReal_mul]
    exact mul_neg_of_pos_of_neg hc ((B ha).2 (l x))

theorem transfer_positive (hh : 0<h) (p : PhasePath h θ) (hr : 0<r)
    (pg : Function.Periodic γ period)
    (v : ∀ x, HasDerivAt γ ((r:ℂ)*direction (θ 0 x)) x)
    (high : ∀ x, 0 < (γ x).im)
    (low : ∀ x, (nativeX (γ 0) r θ h x).im < 0)
    {lam : ℝ} (hl : 0<lam) : ∃ c : ℝ, 0<c ∧ Reaches γ c lam := by
  obtain ⟨ε,he,q⟩ := transfer hh p hr pg v high low
  obtain ⟨c,hc,eq⟩ := fit hr (half_pos he) hl
  refine ⟨c,hc,q c lam hc ?_⟩
  rw [←eq,div_mul_cancel₀ _ (sq_pos_of_pos (mul_pos hc hr)).ne',abs_of_pos (half_pos he)]
  exact half_lt_self he

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.transfer
#print axioms MigrationGeometry.RestartDuhamel.Charge.transfer_positive
