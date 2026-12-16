import PenalizedMigration.BasinOpen

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-! The choice of reference lift does not affect this result. Transfer
the *difference* of angles, which has exactly the same Sobolev size. -/

def Uniform (b : ℂ) (r : ℝ) (f : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∀ y R g, Nearby b r f δ y R g →
    ∀ c lam : ℝ, 0<c → |lam*(c*R)^2| < δ → Migrates (fun x => (c:ℂ)*y x) lam

variable {γ : ℝ → ℂ} {r : ℝ} {f : ℝ → ℝ}

theorem add_angle (a b : ℝ) :
    direction (a+b) = direction a * direction b := by
  rw [direction,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

theorem choose_lift (p : Stable γ r) (c : Chart γ r f) :
    ∃ δ : ℝ, 0 < δ ∧ Uniform (γ 0) r f δ := by
  obtain ⟨F,δ,base,pos,all⟩ := p
  obtain ⟨hr,_,pf,sf,vf⟩ := c
  obtain ⟨_,_,pF,sF,vF⟩ := base
  have same (x : ℝ) : direction (F x) = direction (f x) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') ((vF x).unique (vf x))
  refine ⟨δ,pos,?_⟩
  rintro y R g ⟨⟨hR,py,pg,sg,vg⟩,b,rad,dev⟩
  let G := fun x => g x - f x + F x
  have per : Function.Periodic G period := fun x => by simp only [G,pg x,pf x,pF x]
  have sm : ContDiff ℝ ∞ G := (sg.sub sf).add sF
  have vel (x : ℝ) : HasDerivAt y ((R:ℂ)*direction (G x)) x := by
    unfold G
    rw [add_angle,same,←add_angle,sub_add_cancel]
    exact vg x
  have eq : G-F=g-f := funext fun x => add_sub_cancel_right _ _
  apply all y R G
  rw [←eq] at dev
  exact ⟨⟨hR,py,per,sm,vel⟩,b,rad,dev⟩

theorem at_reference {δ : ℝ} (c : Chart γ r f) (pos : 0<δ) :
    Nearby (γ 0) r f δ γ r f := by
  refine ⟨c,by simpa using pos,by simpa using pos,?_⟩
  simpa [deviation] using sq_pos_of_pos pos

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.choose_lift
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.at_reference
