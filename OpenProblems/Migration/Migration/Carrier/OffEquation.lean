import Migration.Carrier.ProjectedLaw

/-! # An exact expansion at any regular trial position, without imposing the auxiliary equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
variable {τ t x : ℝ} {n : ℕ}

def trial (Y : ℝ → ℝ → ℂ) (p : CellPoint) : Scale :=
  { sample Y p with V := ((3*stress:ℝ):ℂ)*dt Y p.2.2.1 p.2.2.2 }

def tail (Y : ℝ → ℝ → ℂ) (p : CellPoint) :=
  (trial Y p).remainder p.1 p.2.1

def principal (Y : ℝ → ℝ → ℂ) (t a x : ℝ) :=
  headTerm (da Y t a) (da (da Y) t a) (dt Y t a) x

theorem RegularOn.trial_smooth (d : RegularOn Y J) {p : CellPoint} (h : p.2.2.1 ∈ J) :
    Scale.Smooth (trial Y) p := by
  have j := d.sample_smooth (p := p) h
  have l := (dt_smooth (d.smooth _ h p.2.2.2)).comp (f := fun q : CellPoint => q.2.2) p
    contDiffAt_snd.snd
  exact ⟨j.z,j.a,j.f,j.g,j.b,j.c,contDiffAt_const.mul l,j.W⟩

theorem RegularOn.tail_smooth (d : RegularOn Y J) {p : CellPoint} (h : p.2.2.1 ∈ J)
    (u : factor Y p ≠ 0) : ContDiffAt ℝ ∞ (tail Y) p :=
  (d.trial_smooth h).remainder contDiffAt_fst u (d.regular _ h _) contDiffAt_snd.fst

theorem off_equation (d : RegularOn Y J) (b : e ≠ 0) (l : slowTime e τ = t) (h : t ∈ J)
    (u : factor Y (e,x,t,e*x) ≠ 0) :
    ‖factor Y (e,x,t,e*x)‖^3 * normalDefect (track Y e) τ x =
      e*(‖da Y t (e*x)‖^4 * principal Y t (e*x) x) + e^2*tail Y (e,x,t,e*x) := by
  subst t
  have j := d.smooth _ h
  have s := fun a => da_smooth (j a)
  have m := fun a => da_smooth (s a)
  have o := smooth_slice fun a => da_smooth (m a)
  have w : deriv (track Y e τ) =
      modulation e (da Y (slowTime e τ)) (da (da (da Y)) (slowTime e τ)) * T :=
    funext (d.tangent b h)
  have v : (trial Y (e,x,slowTime e τ,e*x)).Matches e
      (modulation e (da Y (slowTime e τ)) (da (da (da Y)) (slowTime e τ))) x :=
    jet e x (fast (smooth_slice s)) (fast (smooth_slice m)) o _ _
  have a := motion_rate (τ := τ) (x := x) b rfl (time_slice (j _)) (time_slice (s _))
    (time_slice (m _))
  rw [normalDefect,track,a.deriv,principal,head_exact (d.regular _ h _)]
  exact v.exact w (modulation_smooth _ (smooth_slice s) o) (d.regular _ h _) u

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.RegularOn.trial_smooth
#print axioms MigrationGeometry.Carrier.Modulation.RegularOn.tail_smooth
#print axioms MigrationGeometry.Carrier.Modulation.off_equation
