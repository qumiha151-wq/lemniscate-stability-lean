import Migration.Carrier.WaveFlow.VerticalResidual

/-! # The exact current and both coefficients needed for its divergence -/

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
namespace Patch
variable (S : Patch) {l h q : ℝ}

theorem Y_x (l h q : ℝ) (hr : r≤0) (x : ℝ) :
    HasDerivAt (fun y => val (S.Y (l,h,q)) r y) (val (S.X (l,h,q)) r x) x := by
  have b := (S.A.first_x (S.amp l q) hr x).add ((height_x (S.correction l q) r x).const_mul h)
  simp only [Y,X,corrected,baseField,linearField,val,map_add,Graph.sc_view]
  exact b

theorem X_x (l h q : ℝ) (hr : r≤0) (x : ℝ) :
    HasDerivAt (fun y => val (S.X (l,h,q)) r y) (val (S.XX (l,h,q)) r x) x := by
  have b := (S.A.second_x (S.amp l q) hr x).add ((height_xx (S.correction l q) r x).const_mul h)
  simp only [X,XX,corrected,baseField,linearField,val,map_add,Graph.sc_view]
  exact b

theorem V_x (l h q r x : ℝ) :
    HasDerivAt (fun y => val (S.V (l,h,q)) r y) (val (S.W (l,h,q)) r x) x := by
  have b := (S.A.rho_x (S.amp l q) r x).add ((dv_x (S.data l q) (S.correction l q) r x).const_mul h)
  simp only [V,W,corrected,baseField,linearField,val,map_add,Graph.sc_view]
  exact b

theorem ds_x {F G : Field} (i : ContDiffAt ℝ ∞ F (l,h,q))
    (j : ContDiffAt ℝ ∞ G (l,h,q))
    (e : ∀ t : ℝ, HasDerivAt (val (F (l,h,t)) r) (val (G (l,h,t)) r x) x) :
    HasDerivAt (val (ds F (l,h,q)) r) (val (ds G (l,h,q)) r x) x := by
  have k := (jet 1 (-r) x).hasFDerivAt.comp_hasDerivAt q
    (s_partial (i.differentiableAt (by simp))).differentiableAt.hasDerivAt
  have a : (fun t => jet 1 (-r) x (F (l,h,t))) = (fun t => val (G (l,h,t)) r x) :=
    funext fun t => (jet_deriv 0 (-r) x (F (l,h,t))).unique (e t)
  have b := (jet_deriv 0 (-r) x (ds F (l,h,q)))
  apply b.congr_deriv
  exact k.unique ((val_s j r x).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq a))

theorem slope_x (hl : |l|≤S.δ) (hh : |h|≤1) (hq : q∈S.K) (hr : r≤0) (x : ℝ) :
    HasDerivAt (fun y => val (S.slope (l,h,q)) r y) (val (S.slopeX (l,h,q)) r x) x := by
  have d := ds_x (S.Y_small.smooth l hl h hh q hq) (S.X_small.smooth l hl h hh q hq)
    (fun t => S.Y_x l h t hr x)
  simp only [slope,slopeX,drift,val,map_add,Graph.sc_view]
  exact (S.X_x l h q hr x).add ((d.add ((S.Y_x l h q hr x).const_mul (S.β q))).const_mul h)

end Patch
end Slow

end

/-! ## Exact divergence form of the nonlinear current and its leading term -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
namespace Patch
variable {S : Patch} {l h q : ℝ}


theorem current_value (S : Patch) (d : Field) (l h q r x : ℝ) :
    val (S.current d (l,h,q)) r x =
    (1+val (d (l,h,q)) r x)^2 * val (S.W (l,h,q)) r x -
    2*(1+val (d (l,h,q)) r x)^3 * (val (S.slope (l,h,q)) r x * val (S.slopeX (l,h,q)) r x) +
    h*((1+val (S.V (l,h,q)) r x) * val (massJet S.β (strain d) (l,h,q)) r x) := by
  simp only [current,square,val,map_sub,map_add,Graph.sc_view,view_times,view_plusOne]
  ring

namespace Ratio
variable {d : Field} {ε : ℝ} (p : S.Ratio d ε)
include p

theorem ratio_exact (hl : |l|≤ε) (hh : |h|≤1) (hq : q∈S.K) (r x : ℝ) :
    1+val (d (l,h,q)) r x =
      (1+val (S.V (l,h,q)) r x) / (1+val (S.slope (l,h,q)) r x ^ 2) :=
  (eq_div_iff (by positivity)).mpr (p.value hl hh hq r x)

theorem strain_exact (hl : |l|≤ε) (hh : |h|≤1) (hq : q∈S.K) (r x : ℝ) :
    val (strain d (l,h,q)) r x =
      factorB (val (S.slope (l,h,q)) r x) (val (S.V (l,h,q)) r x) := by
  rw [factorB,←div_pow,←p.ratio_exact hl hh hq]
  simp only [strain,val,map_add,Graph.sc_view,view_times]
  ring

theorem current_exact (hl : |l|≤ε) (hh : |h|≤1) (hq : q∈S.K) (hr : r≤0) (x : ℝ) :
    val (S.current d (l,h,q)) r x = (1+val (S.V (l,h,q)) r x) *
      (deriv (val (strain d (l,h,q)) r) x + h * val (massJet S.β (strain d) (l,h,q)) r x) := by
  have f := factorB_deriv (S.slope_x (hl.trans p.le) hh hq hr x) (S.V_x l h q r x)
  rw [current_value,p.ratio_exact hl hh hq,mul_add (1+val (S.V (l,h,q)) r x)
    (deriv _ _),funext (p.strain_exact hl hh hq r),f,fluxB]
  field_simp

theorem current_zero (hl : |l|≤ε) (hq : q∈S.K) (hr : r≤0) (x : ℝ) :
    val (S.current d (l,0,q)) r x = val (S.A.transport (S.amp l q)) r x := by
  have a := (S.valid (hl.trans p.le) hq).1
  have e : val (strain d (l,0,q)) r = B (S.amp l q) (S.A.H (S.amp l q)) r :=
    funext fun t => (p.strain_zero hl hq r t).trans (S.A.strain_value a hr t)
  rw [p.current_exact hl (by simp) hq hr,V,corrected_zero,zero_mul,add_zero,
    S.A.transport_value a hr,J,e]
  rfl

end Ratio
end Patch
end Slow

end

/-! ## Slow source identities and cancellation of the first variation of the current -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
namespace Patch
variable {S : Patch} {l h q : ℝ}
namespace Ratio
variable {d : Field} {ε : ℝ} (p : S.Ratio d ε)

include p

theorem strain_source (hl : |l|≤ε) (hq : q∈interior S.K) (r x : ℝ) :
    (1+val (S.V (l,0,q)) r x) * val (massJet S.β (strain d) (l,0,q)) r x =
      val (S.data l q 7) r x := by
  have i := interior_subset hq
  have w := S.mass_zero (r:=r) (x:=x)
    (S.valid (hl.trans p.le) i).2.2.2.2.2.2.2.1
    ((strain_small p.small).smooth l hl 0 (by simp) q i)
    (by filter_upwards [mem_interior_iff_mem_nhds.mp hq] with t ht
        exact p.strain_zero hl ht r x)
  rw [V,corrected_zero,w]
  change _ = view (-r) x (plusOne (S.A.rho (S.amp l q))
    (Pattern.divergenceTerm S.A.strain (schedule S.D S.β (l,q))))
  rw [view_plusOne]
  rfl

theorem current_source (hl : |l|≤ε) (hq : q∈interior S.K) (hr : r≤0) (x : ℝ) :
    val (massJet S.β (S.current d) (l,0,q)) r x = val (S.data l q 8) r x := by
  have i := interior_subset hq
  exact S.mass_zero (r:=r) (x:=x) (S.valid (hl.trans p.le) i).2.2.2.2.2.2.2.2
    (p.current_small.smooth l hl 0 (by simp) q i)
    (by filter_upwards [mem_interior_iff_mem_nhds.mp hq] with t ht
        exact p.current_zero hl ht hr x)

theorem current_h (hl : |l|≤ε) (hq : q∈interior S.K) (r x : ℝ) :
    HasDerivAt (fun h => val (S.current d (l,h,q)) r x)
      (val (flux (S.data l q) (S.correction l q)) r x) 0 := by
  have i := interior_subset hq
  have a := hl.trans p.le
  have A := (p.ratio_h hl i r x).const_add 1
  have B := (A.pow 2).mul (S.corrected_h (vx S.A.H) dw l q r x)
  have C := ((A.pow 3).const_mul 2).mul ((S.slope_h a i r x).mul (S.slopeX_h a i r x))
  have D := ((strain_small p.small).massJet_smooth S.run.b).smooth l hl 0 (by simp) q i
  have E := ((S.corrected_h S.A.rho dv l q r x).const_add 1).mul (val_h D r x)
  simp only [current_value]
  apply (increment (B.sub C) E.differentiableAt).congr_deriv
  have F := p.strain_source hl hq r x
  rw [V,corrected_zero] at F
  rw [(S.solves a i).current]
  norm_num only [Pi.mul_apply,Pi.pow_apply,F,p.ratio_zero hl i,slope_zero,slopeX_zero,
    corrected_zero,show px S.A.H (S.amp l q) = S.data l q 0 from rfl,
    show pxx S.A.H (S.amp l q) = S.data l q 1 from rfl,
    show vx S.A.H (S.amp l q) = S.data l q 3 from rfl]
  ring

end Ratio
end Patch
end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.ds_x
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.slope_x
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Ratio.current_exact
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Ratio.current_zero
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Ratio.current_source
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Ratio.current_h
