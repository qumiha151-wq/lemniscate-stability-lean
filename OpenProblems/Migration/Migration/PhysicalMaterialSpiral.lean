import Migration.MaterialLabelLimit
import Migration.SpiralMaterialProjection

noncomputable section
open Filter Set
open scoped Topology ContDiff
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Rotating.UnitLoop
open SpiralMaterial
variable {L : ℝ} (c : UnitLoop L)

/-- The tangential speed of the similarity motion is precisely the companion.
Cancelling it in the moving arclength label gives the physical normal gauge. -/
theorem normal_label_speed {a b s : ℝ} :
    (a*c.x s-a*b*c.y s)*deriv c.x s+(a*c.y s+a*b*c.x s)*deriv c.y s=
      c.forceCompanion a b s := by
  simp only [forceCompanion,q,p,tangentSupport,normalSupport,Pi.zero_apply,sub_zero]
  ring

private theorem companion_smooth (a b : ℝ) : ContDiff ℝ 1 (fun s=> -c.forceCompanion a b s) := by
  have x : ContDiff ℝ 1 c.x := c.hx.of_le (by simp)
  have y : ContDiff ℝ 1 c.y := c.hy.of_le (by simp)
  have dx : ContDiff ℝ 1 (deriv c.x) := ((contDiff_infty_iff_deriv.mp c.hx).2).of_le (by simp)
  have dy : ContDiff ℝ 1 (deriv c.y) := ((contDiff_infty_iff_deriv.mp c.hy).2).of_le (by simp)
  simp only [forceCompanion,q,p,tangentSupport,normalSupport,Pi.zero_apply,sub_zero]
  fun_prop

/-- In a periodic rotating profile a single zero of the tangential speed
confines every physical material label between two stationary translates. -/
theorem normal_label_converges {a b : ℝ} (lp : 0<L) {z : ℝ} (zero : c.forceCompanion a b z=0)
    (ξ : ℝ→ℝ) (d : ∀t,HasDerivAt ξ (-c.forceCompanion a b (ξ t)) t) :
    ∃s,Tendsto ξ atTop (𝓝 s) := by
  have per : Function.Periodic (c.forceCompanion a b) L := by
    intro y
    simp only [forceCompanion,tangentSupport_periodic c.px c.py 0 y,c.perP 0 y,q]
  obtain ⟨n,hn⟩:=exists_nat_gt (|ξ 0-z|/L)
  have far:=(div_lt_iff₀ lp).mp hn
  have left := per.sub_nat_mul_eq (x:=z) n
  have right := per.nat_mul n z
  obtain ⟨s,_,lim⟩:=label_limit_between_equilibria (c.companion_smooth a b) d
    (show -c.forceCompanion a b (z-n*L)=0 by rw [left,zero,neg_zero])
    (show -c.forceCompanion a b (z+n*L)=0 by rw [right,zero,neg_zero])
    (by linarith [neg_abs_le (ξ 0-z)]) (by linarith [le_abs_self (ξ 0-z)])
  exact ⟨s,lim⟩

/-- Every normal material trajectory on a centre-avoiding rotating expander
with a stationary label attains arbitrarily late heights on either side of
every line, for positive pitch and the logarithmic similarity clock. -/
theorem material_on_both_sides {a b : ℝ} (ap : 0<a) (bp : 0<b) (lp : 0<L)
    (sol : c.IsRotating a b) (avoid : ∀s,c.F s=0 → c.forceCompanion a b s≠0)
    {z : ℝ} (zero : c.forceCompanion a b z=0)
    (ξ : ℝ→ℝ) (d : ∀t,HasDerivAt ξ (-c.forceCompanion a b (ξ t)) t)
    {ex ey : ℝ} (unit : ex^2+ey^2=1) (T H : ℝ) :
    let f:=fun t=>ex*c.x (ξ t)+ey*c.y (ξ t)
    let g:=fun t=>ex*c.y (ξ t)-ey*c.x (ξ t)
    (∃t≥T,H<height a (a*b) f g t) ∧ (∃t≥T,height a (a*b) f g t<H) := by
  obtain ⟨s,lim⟩:=c.normal_label_converges lp zero ξ d
  have lx:=c.hx.continuous.continuousAt.tendsto.comp lim
  have ly:=c.hy.continuous.continuousAt.tendsto.comp lim
  apply both_sides_of_limit ap (mul_pos ap bp) ((lx.const_mul ex).add (ly.const_mul ey))
    ((ly.const_mul ex).sub (lx.const_mul ey))
  by_contra! no
  have loc : c.x s=0 ∧ c.y s=0 := by
    constructor
    · linear_combination ex*no.1-ey*no.2-c.x s*unit
    · linear_combination ey*no.1+ex*no.2-c.y s*unit
  obtain ⟨h,F⟩:=(c.force_pair_eq_zero_iff ap sol).mpr loc
  exact avoid s F h

end MigrationGeometry.Rotating.UnitLoop
#print axioms MigrationGeometry.Rotating.UnitLoop.material_on_both_sides

