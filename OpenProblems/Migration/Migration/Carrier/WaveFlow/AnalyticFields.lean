import Migration.Carrier.WaveFlow.SlowEquations

/-! # Analytic representatives for the leading height, density, strain and current -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary

abbrev Analytic {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) := ContDiffAt ℝ ω f 0

private theorem bilin_at {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : F →L[ℝ] F →L[ℝ] F)
    {p q : E → F} {z : E} (h : ContDiffAt ℝ ω p z) (g : ContDiffAt ℝ ω q z) :
    ContDiffAt ℝ ω (fun y => B (p y) (q y)) z :=
  B.isBoundedBilinearMap.contDiff.contDiffAt.comp z (h.prodMk g)

theorem eval_times {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : E → Waves} {z : E} (h : ContDiffAt ℝ ω p z) (g : ContDiffAt ℝ ω q z) :
    ContDiffAt ℝ ω (fun y => times (p y) (q y)) z :=
  bilin_at (F:=Waves) times h g

def px (H : ℝ → Data) (a : ℝ) := a • Auxiliary.slope (a^2) (H a).1
def pxx (H : ℝ → Data) (a : ℝ) := a • second (a^2) (H a).1
def vx (H : ℝ → Data) (a : ℝ) := a^2 • gradient (H a).2

theorem px_smooth {H : ℝ → Data} (h : Analytic H) : Analytic (px H) :=
  contDiffAt_id.smul (contDiffAt_const.add ((contDiffAt_id.pow 2).smul
    ((Law.heat.lift 1 (by decide)).contDiff.contDiffAt.comp 0 h.fst)))

theorem v_smooth {H : ℝ → Data} (h : Analytic H) : Analytic (fun a => fraction a (H a)) :=
  (contDiffAt_id.pow 2).smul (density.contDiff.contDiffAt.comp 0 h.snd)

structure Pattern where
  H : ℝ → Data
  d : ℝ → Waves
  smooth : Analytic H
  dsmooth : Analytic d
  zero : d 0 = 0
  valid : ∀ᶠ a in 𝓝 (0:ℝ), balanced (a^2) (H a) ∧
    d a = divisor (px H a) (fraction a (H a)) (d a)

namespace Pattern

theorem realize (K : ℝ → Data) (h : Analytic K)
    (e : ∀ᶠ z in 𝓝 (0:ℝ), balanced z (K z)) :
    ∃ A : Pattern, A.H = fun a => K (a^2) := by
  let H := fun a : ℝ => K (a^2)
  have m : Analytic H := by
    have d : ContDiffAt ℝ ω K ((0:ℝ)^2) := by simpa using h
    exact d.comp 0 (f:=fun a : ℝ => a^2) (contDiffAt_id.pow 2)
  let w := fun a => (px H a,fraction a (H a))
  have b : w 0 = 0 := by simp [w,px,fraction]
  have t : Analytic w := (px_smooth m).prodMk (v_smooth m)
  obtain ⟨D,C,_,o,q⟩ := ratio
  have d : ContDiffAt ℝ ω D (w 0) := by rw [b]; exact q.self_of_nhds.1
  have s : Tendsto (fun a : ℝ => a^2) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).pow 2
  have l : Tendsto w (𝓝 0) (𝓝 0) := b ▸ t.continuousAt.tendsto
  refine ⟨⟨H,D ∘ w,m,d.comp 0 t,by rw [Function.comp_apply,b,o],?_⟩,rfl⟩
  filter_upwards [s.eventually e,l.eventually q] with a g r
  exact ⟨g,r.2.1⟩

theorem exists_pattern : ∃ A : Pattern, A.H 0 = base := by
  obtain ⟨K,z,k,e⟩ := branch
  obtain ⟨A,h⟩ := realize K k e
  exact ⟨A,by rw [h]; simpa using z⟩

end Pattern
end Slow

end

/-! ## Space derivatives and physical values of all nonlinear fields -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
namespace Pattern
variable (A : Pattern)

def main (a : ℝ) := pulse a (A.H a)
def rho (a : ℝ) := fraction a (A.H a)
def strain (a : ℝ) := A.d a + (1/2:ℝ) • times (A.d a) (A.d a)
def transport (a : ℝ) := vx A.H a + a^2 • (A.H a).2

theorem main_analytic : Analytic A.main :=
  contDiffAt_id.smul (contDiffAt_const.add ((contDiffAt_id.pow 2).smul
    (Law.heat.run.contDiff.contDiffAt.comp 0 A.smooth.fst)))

theorem rho_analytic : Analytic A.rho := v_smooth A.smooth

theorem bend_analytic : Analytic (pxx A.H) :=
  contDiffAt_id.smul (contDiffAt_const.add ((contDiffAt_id.pow 2).smul
    ((Law.heat.lift 2 le_rfl).contDiff.contDiffAt.comp 0 A.smooth.fst)))

theorem grad_analytic : Analytic (vx A.H) :=
  (contDiffAt_id.pow 2).smul (gradient.contDiff.contDiffAt.comp 0 A.smooth.snd)

theorem strain_analytic : Analytic A.strain :=
  A.dsmooth.add ((contDiffAt_const (c:=(1/2:ℝ))).smul (eval_times A.dsmooth A.dsmooth))

theorem transport_analytic : Analytic A.transport :=
  A.grad_analytic.add ((contDiffAt_id.pow 2).smul A.smooth.snd)

def Valid (a : ℝ) : Prop := balanced (a^2) (A.H a) ∧
  A.d a = divisor (px A.H a) (A.rho a) (A.d a)

theorem near : ∀ᶠ a in 𝓝 (0:ℝ), A.Valid a := A.valid

theorem first_x (a : ℝ) (hr : r≤0) (x : ℝ) :
    HasDerivAt (val (A.main a) r) (val (px A.H a) r x) x := by
  rw [val,px,Graph.sc_view,slope_value _ _ _ (neg_nonneg.mpr hr)]
  exact pulse_deriv ..

theorem second_x (a : ℝ) (hr : r≤0) (x : ℝ) :
    HasDerivAt (val (px A.H a) r) (val (pxx A.H a) r x) x := by
  unfold val px pxx
  simp only [Graph.sc_view,slope_value _ _ _ (neg_nonneg.mpr hr),
    second_value _ _ _ (neg_nonneg.mpr hr)]
  exact (jet_deriv 1 _ _ _).const_mul a

theorem rho_x (a r x : ℝ) :
    HasDerivAt (val (A.rho a) r) (val (vx A.H a) r x) x := by
  rw [val,vx,Graph.sc_view,gradient_value]
  exact fraction_deriv ..

theorem ratio_value (k : A.Valid a) (r x : ℝ) :
    1 + val (A.d a) r x = (1+val (A.rho a) r x) / (1+(val (px A.H a) r x)^2) :=
  (eq_div_iff (by positivity)).mpr (divisor_value _ _ _ k.2 (-r) x)

theorem strain_value (k : A.Valid a) (hr : r≤0) (x : ℝ) :
    val (A.strain a) r x = B a (A.H a) r x := by
  have d := A.ratio_value k r x
  have h : deriv (P a (A.H a) r) x = val (px A.H a) r x := (A.first_x a hr x).deriv
  rw [B,h,factorB,←div_pow,←show 1 + val (A.d a) r x =
    (1+V a (A.H a) r x)/(1+(val (px A.H a) r x)^2) from d]
  simp only [val,strain,map_add,Graph.sc_view,view_times]
  ring

theorem transport_value (k : A.Valid a) (hr : r≤0) (x : ℝ) :
    val (A.transport a) r x = J a (A.H a) r x := by
  rw [k.1.current_eq hr x,val,transport,vx,map_add,Graph.sc_view,Graph.sc_view,gradient_value]
  ring

theorem D_square (a r x : ℝ) :
    1+2*val (A.strain a) r x = (1+val (A.d a) r x)^2 := by
  simp only [val,strain,map_add,Graph.sc_view,view_times]
  ring

end Pattern
end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Pattern.realize
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Pattern.exists_pattern
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Pattern.strain_value
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Pattern.transport_value
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Pattern.second_x
