import Migration.Carrier.WaveFlow.CorrectedFields

/-! # Exact first derivatives of slope, curvature and ratio -/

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
open Pattern

theorem corrected_zero (F : ℝ → Waves) (G : Input → Correction → Waves) (l q : ℝ) :
    S.corrected F G (l,0,q) = F (S.amp l q) := by
  rw [corrected,zero_smul,add_zero,baseField]

theorem corrected_h (F : ℝ → Waves) (G : Input → Correction → Waves) (l q r x : ℝ) :
    HasDerivAt (fun h => val (S.corrected F G (l,h,q)) r x)
      (val (G (S.data l q) (S.correction l q)) r x) 0 := by
  simp only [val,corrected,map_add,Graph.sc_view,linearField,baseField]
  exact ((hasDerivAt_id' (0:ℝ)).mul_const _).const_add _ |>.congr_deriv (one_mul _)

theorem slope_zero (l q : ℝ) : S.slope (l,0,q) = px S.A.H (S.amp l q) := by
  rw [slope,zero_smul,add_zero,X,corrected_zero]

theorem slopeX_zero (l q : ℝ) : S.slopeX (l,0,q) = pxx S.A.H (S.amp l q) := by
  rw [slopeX,zero_smul,add_zero,XX,corrected_zero]

theorem bend_zero (l q : ℝ) : S.bend (l,0,q) = pxx S.A.H (S.amp l q) := by
  rw [bend,zero_smul,add_zero,slopeX_zero]

theorem amp_deriv {F : ℝ → Waves} (d : ContDiffAt ℝ ω F (S.amp l q)) :
    HasDerivAt (fun t => F (S.amp l t)) ((l*deriv S.D q) • deriv F (S.amp l q)) q :=
  (d.differentiableAt (by simp)).hasDerivAt.scomp q
    (((S.run.d.differentiable (by simp)) q).hasDerivAt.const_mul l)

theorem drift_zero {F : ℝ → Waves} {G : Field} (d : ContDiffAt ℝ ω F (S.amp l q))
    (e : ∀ t, G (l,0,t) = F (S.amp l t)) :
    S.drift G (l,0,q) = driftTerm F (schedule S.D S.β (l,q)) := by
  unfold drift ds
  rw [funext e,(S.amp_deriv d).deriv,e,add_comm]
  rfl

theorem mass_zero {F : ℝ → Waves} {G : Field} (d : ContDiffAt ℝ ω F (S.amp l q))
    (g : ContDiffAt ℝ ∞ G (l,0,q)) (e : ∀ᶠ t in 𝓝 q,
      val (G (l,0,t)) r x = val (F (S.amp l t)) r x) :
    val (massJet S.β G (l,0,q)) r x =
      val (divergenceTerm F (schedule S.D S.β (l,q))) r x := by
  have b := (view (-r) x).hasFDerivAt.comp_hasDerivAt q (S.amp_deriv d)
  have y := (val_s g r x).unique (b.congr_of_eventuallyEq e)
  simp only [val] at y e
  simp only [val,massJet,map_add,Graph.sc_view,y,e.self_of_nhds,divergenceTerm,schedule,
    amp,add_comm]

end Patch
end Slow

end

/-! ## Two distinct variations of the fast and total slope derivatives -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
namespace Patch
variable (S : Patch) {l h q : ℝ}

theorem increment {f g : ℝ → ℝ} {a : ℝ} (j : HasDerivAt f a 0)
    (k : DifferentiableAt ℝ g 0) :
    HasDerivAt (fun h => f h + h*g h) (a + g 0) 0 := by
  apply (j.add ((hasDerivAt_id' (0:ℝ)).mul k.hasDerivAt)).congr_deriv
  simp

theorem add_first {F G : Field} {a : ℝ}
    (j : HasDerivAt (fun h => val (F (l,h,q)) r x) a 0)
    (k : ContDiffAt ℝ ∞ G (l,0,q)) :
    HasDerivAt (fun h => val (F (l,h,q) + h • G (l,h,q)) r x)
      (a + val (G (l,0,q)) r x) 0 := by
  simpa only [val,map_add,Graph.sc_view] using
    increment j (val_h k r x).differentiableAt

theorem slope_h (hl : |l|≤S.δ) (hq : q∈S.K) (r x : ℝ) :
    HasDerivAt (fun h => val (S.slope (l,h,q)) r x)
      (val (dp (S.data l q) (S.correction l q)) r x) 0 := by
  have d := S.drift_zero (G:=S.Y) (S.valid hl hq).2.1 (S.corrected_zero _ _ l)
  have w := (S.drift_small S.Y_small).smooth l hl 0 (by simp) q hq
  have a := add_first (F:=S.X) (S.corrected_h _ _ l q r x) w
  rw [d] at a
  rw [val,dp,map_add]
  exact a

theorem slopeX_h (hl : |l|≤S.δ) (hq : q∈S.K) (r x : ℝ) :
    HasDerivAt (fun h => val (S.slopeX (l,h,q)) r x)
      (val (dq (S.data l q) (S.correction l q)) r x) 0 := by
  have d := S.drift_zero (G:=S.X) (S.valid hl hq).2.2.1 (S.corrected_zero _ _ l)
  have w := (S.drift_small S.X_small).smooth l hl 0 (by simp) q hq
  have a := add_first (F:=S.XX) (S.corrected_h _ _ l q r x) w
  rw [d] at a
  rw [val,dq,map_add]
  exact a

theorem bend_h (hl : |l|≤S.δ) (hq : q∈S.K) (r x : ℝ) :
    HasDerivAt (fun h => val (S.bend (l,h,q)) r x)
      (val (fxx (S.correction l q)) r x + 2*val (S.data l q 5) r x) 0 := by
  have d := S.drift_zero (G:=S.slope) (S.valid hl hq).2.2.1 (S.slope_zero l)
  have w := (S.drift_small S.slope_small).smooth l hl 0 (by simp) q hq
  have a := add_first (S.slopeX_h hl hq r x) w
  rw [d] at a
  apply a.congr_deriv
  rw [val,dq,map_add,add_assoc,two_mul]
  rfl

end Patch
end Slow

end

/-! ## The linearized divisor determines the true derivative of the ratio -/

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

theorem value (hl : |l|≤ε) (hh : |h|≤1) (hq : q∈S.K) (r x : ℝ) :
    (1+val (d (l,h,q)) r x) * (1+val (S.slope (l,h,q)) r x ^ 2) =
      1+val (S.V (l,h,q)) r x :=
  divisor_value _ _ _ (p.equation l hl h hh q hq) (-r) x

theorem ratio_zero (hl : |l|≤ε) (hq : q∈S.K) (r x : ℝ) :
    val (d (l,0,q)) r x = val (S.data l q 2) r x := by
  have a := p.value hl (h:=0) (by simp) hq r x
  rw [slope_zero,V,corrected_zero] at a
  apply add_left_cancel (a:=(1:ℝ))
  exact ((eq_div_iff (by positivity)).mpr a).trans
    (S.A.ratio_value (S.valid (hl.trans p.le) hq).1 r x).symm

theorem strain_zero (hl : |l|≤ε) (hq : q∈S.K) (r x : ℝ) :
    val (strain d (l,0,q)) r x = val (S.A.strain (S.amp l q)) r x := by
  have e := p.ratio_zero hl hq r x
  simp only [strain,Pattern.strain,val,map_add,Graph.sc_view,view_times] at *
  rw [e]
  rfl

omit p in
theorem differentiate {D P V : ℝ → ℝ} {b c a : ℝ}
    (dD : DifferentiableAt ℝ D 0) (dP : HasDerivAt P b 0) (dV : HasDerivAt V c 0)
    (eq : ∀ᶠ h in 𝓝 (0:ℝ), (1+D h) * (1+P h^2) = 1+V h)
    (lin : a * (1+P 0^2) + (1+D 0)*(2*P 0*b) = c) :
    HasDerivAt D a 0 := by
  have j := (dD.hasDerivAt.const_add 1).mul ((dP.pow 2).const_add 1)
  have w := j.unique ((dV.const_add 1).congr_of_eventuallyEq eq)
  apply dD.hasDerivAt.congr_deriv
  apply mul_right_cancel₀ (by positivity : (1+P 0^2)≠0)
  norm_num at w
  linear_combination w - lin

theorem ratio_h (hl : |l|≤ε) (hq : q∈S.K) (r x : ℝ) :
    HasDerivAt (fun h => val (d (l,h,q)) r x)
      (val (dd (S.data l q) (S.correction l q)) r x) 0 := by
  refine differentiate (V:=fun h => val (S.V (l,h,q)) r x)
    (val_h (p.small.smooth l hl 0 (by simp) q hq) r x).differentiableAt
    (S.slope_h (hl.trans p.le) hq r x) (S.corrected_h S.A.rho dv l q r x) ?_ ?_
  · filter_upwards [Icc_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1)]
      with h hh
    exact p.value hl (abs_le.mpr hh) hq r x
  · rw [slope_zero,p.ratio_zero hl hq]
    exact (S.solves (hl.trans p.le) hq).ratio r x

end Ratio
end Patch
end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.drift_zero
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.mass_zero
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.slope_h
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.slopeX_h
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.bend_h
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Ratio.strain_zero
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Patch.Ratio.ratio_h
