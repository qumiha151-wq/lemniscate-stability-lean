import PenalizedMigration.BasinNorm
import PenalizedMigration.BasinTransfer
import PenalizedMigration.ChargeProof

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-! Openness of strict migration for closed constant-speed immersions
of turning number zero, in the H³ topology on a periodic angle lift. -/

def Chart (γ : ℝ → ℂ) (r : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < r ∧ Function.Periodic γ period ∧ Function.Periodic f period ∧ ContDiff ℝ ∞ f ∧
    ∀ x, HasDerivAt γ ((r:ℂ)*direction (f x)) x

def Nearby (b : ℂ) (r : ℝ) (f : ℝ → ℝ) (δ : ℝ)
    (y : ℝ → ℂ) (R : ℝ) (g : ℝ → ℝ) : Prop :=
  Chart y R g ∧ dist (y 0) b < δ ∧ |R-r| < δ ∧ deviation (g-f) < δ^2

def Stable (γ : ℝ → ℂ) (r : ℝ) : Prop :=
  ∃ f δ, Chart γ r f ∧ 0 < δ ∧
    ∀ y R g, Nearby (γ 0) r f δ y R g →
      ∀ c lam : ℝ, 0<c → |lam*(c*R)^2| < δ → Migrates (fun x => (c:ℂ)*y x) lam

variable {h : ℝ} {θ : ℝ → ℝ → ℝ} {γ : ℝ → ℂ} {r : ℝ}

/-- A single strict free crossing controls a full neighbourhood of smooth
closed launches and a common interval of dimensionless length penalties. -/
theorem stable (hh : 0<h) (p : PhasePath h θ) (hr : 0<r)
    (pg : Function.Periodic γ period)
    (v : ∀ x, HasDerivAt γ ((r:ℂ)*direction (θ 0 x)) x)
    (hi : ∀ x, 0 < (γ x).im)
    (lo : ∀ x, (nativeX (γ 0) r θ h x).im < 0) : Stable γ r := by
  obtain ⟨e,pos,all⟩ := transfer hh (reference hh p v hi lo)
  have hp : 0 < factor := zero_lt_one.trans_le factor_ge
  let δ := e / factor
  have hδ : 0 < δ := div_pos pos hp
  have de : δ ≤ e := div_le_self pos.le factor_ge
  refine ⟨θ 0,δ,⟨hr,pg,p.periodic 0,p.smooth 0,v⟩,hδ,?_⟩
  rintro y R g ⟨⟨hR,py,per,smooth,vel⟩,b,rad,dev⟩ c lam hc pen
  have m := data_close per smooth (p.periodic 0) (p.smooth 0) hδ dev
  rw [show factor*δ=e from mul_div_cancel₀ _ hp.ne'] at m
  have close : dist (y 0,R,realData g per smooth) (γ 0,r,p.datum 0) < e := by
    rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq]
    exact max_lt (b.trans_le de) (max_lt (rad.trans_le de) m)
  exact (all y R g per smooth hR py vel close c lam hc (pen.trans_le de)).classical

theorem carrier_stable (p : Carrier γ r) (hr : 0<r)
    (pg : Function.Periodic γ period) (hi : ∀ x, 0 < (γ x).im) : Stable γ r := by
  obtain ⟨h,θ,hh,q,v,lo⟩ := p
  exact stable hh q hr pg v hi lo

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.stable
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.carrier_stable
