import Migration.Carrier.WaveFlow.DensityResidual

/-! # Differentiating a sampled wave in both arguments -/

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

theorem fast_step (j : ℕ) (t x h : ℝ) (v : Waves) :
    ‖jet j t (x+h) v - jet j t x v‖ ≤
      fall t * (j+1).factorial * ‖v‖ * ‖h‖ := by
  have b := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f:=fun y => jet j t y v) (C:=fall t * (j+1).factorial * ‖v‖)
    (fun y _ => (jet_deriv j t y v).differentiableAt)
    (fun y _ => by rw [(jet_deriv j t y v).deriv,Real.norm_eq_abs]; exact jet_bound ..)
    (mem_univ x) (mem_univ (x+h))
  simpa using b

/-- The fast derivative exists even in operator norm. -/
theorem jet_operator (j : ℕ) (t x : ℝ) : HasDerivAt (jet j t) (jet (j+1) t x) x := by
  refine (hasDerivAt_iff_isLittleO_nhds_zero (f:=jet j t) (f':=jet (j+1) t x) (x:=x)).mpr ?_
  apply Asymptotics.IsBigO.trans_isLittleO _ (Asymptotics.isLittleO_pow_id (by decide : 1<2))
  let C := fall t * (j+2).factorial
  have c : 0≤C := by unfold C fall; positivity
  refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun h => ?_)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let F := fun y => jet j t (x+y) v - y * jet (j+1) t x v
  have b (y : ℝ) : HasDerivAt F (jet (j+1) t (x+y) v - jet (j+1) t x v) y := by
    apply (((jet_deriv j t (x+y) v).comp y ((hasDerivAt_id' y).const_add x)).sub
      ((hasDerivAt_id' y).mul_const _)).congr_deriv
    simp
  have e := (convex_Icc (-|h|) |h|).norm_image_sub_le_of_norm_deriv_le
    (f:=F) (C:=C * ‖v‖ * ‖h‖) (fun y _ => (b y).differentiableAt)
    (fun y hy => by
      rw [(b y).deriv]
      exact (fast_step _ _ _ _ _).trans (mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using abs_le.mpr hy : ‖y‖≤‖h‖)
        (show 0 ≤ C*‖v‖ by positivity)))
    (abs_le.mp (by simp : |(0:ℝ)|≤|h|)) (abs_le.mp le_rfl)
  simp only [F,zero_mul,sub_zero,add_zero] at e
  rw [sub_apply,sub_apply,smul_apply,
    smul_eq_mul,sub_right_comm]
  apply e.trans_eq
  rw [norm_pow]
  ring

theorem jet_operator_smooth (j : ℕ) (t : ℝ) : ContDiff ℝ ∞ (jet j t) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing j with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (jet_operator j t x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    exact ⟨fun x => (jet_operator j t x).differentiableAt,by simp,
      by rw [show deriv (jet j t) = jet (j+1) t from funext fun x => HasDerivAt.deriv (f:=jet j t) (f':=jet (j+1) t x) (x:=x) (jet_operator j t x)]; exact ih (j+1)⟩

end Slow

end

/-! ## Differentiating a wave along the physical angle including its moving evaluation point -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary
namespace Diagonal
variable {F G : Field} {N l q : ℝ}

def sample (F : Field) (l N r q : ℝ) := val (F (l,N⁻¹,q)) r (N*q)

def fast (F : Field) (l N r q : ℝ) := deriv (val (F (l,N⁻¹,q)) r) (N*q)

theorem sample_q (a : ContDiffAt ℝ ∞ F (l,N⁻¹,q)) (r : ℝ) :
    HasDerivAt (sample F l N r) (N * fast F l N r q + sample (ds F) l N r q) q := by
  have j := HasDerivAt.scomp (g₁:=jet 0 (-r)) (g₁':=jet 1 (-r) (N*q)) q
    (jet_operator 0 (-r) (N*q)) ((hasDerivAt_id' q).const_mul N)
  have u := (s_partial (a.differentiableAt (by simp))).differentiableAt.hasDerivAt
  apply (j.clm_apply u).congr_deriv
  rw [fast,show deriv (val (F (l,N⁻¹,q)) r) (N*q) =
    jet 1 (-r) (N*q) (F (l,N⁻¹,q)) from (jet_deriv 0 _ _ _).deriv]
  rw [mul_one,smul_apply,smul_eq_mul]
  rfl

theorem sample_smooth (a : ContDiffAt ℝ ∞ F (l,N⁻¹,q)) (r : ℝ) :
    ContDiffAt ℝ ∞ (sample F l N r) q := by
  have i : ContDiff ℝ ∞ (fun y => jet 0 (-r) (N*y)) :=
    (jet_operator_smooth 0 (-r)).comp (contDiff_const.mul contDiff_id)
  exact i.contDiffAt.clm_apply (a.comp q (f:=fun y => (l,N⁻¹,y))
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)))

theorem scaled_q (a : ContDiffAt ℝ ∞ F (l,N⁻¹,q)) (r : ℝ)
    {w : ℝ → ℝ} {b : ℝ} (hw : HasDerivAt w (w q*b) q) (n : N≠0) :
    HasDerivAt (fun y => w y * sample F l N r y)
      (N*w q*(fast F l N r q + N⁻¹ * (sample (ds F) l N r q + b*sample F l N r q))) q := by
  apply (hw.mul (sample_q a r)).congr_deriv
  field_simp
  ring

theorem mass_q (a : ContDiffAt ℝ ∞ F (l,N⁻¹,q)) (r : ℝ)
    {w β : ℝ → ℝ} (hw : HasDerivAt w (w q*β q) q) (n : N≠0) :
    HasDerivAt (fun y => w y ^ 2 * sample F l N r y)
      (N*w q^2*(fast F l N r q + N⁻¹ * sample (massJet β F) l N r q)) q := by
  have g : HasDerivAt (fun y => w y^2) (w q^2 * (2*β q)) q := by
    apply (hw.pow 2).congr_deriv
    norm_num
    ring
  simpa only [sample,massJet,val,map_add,Graph.sc_view] using scaled_q a r g n

end Diagonal
end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.jet_operator
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.jet_operator_smooth
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Diagonal.sample_q
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Diagonal.sample_smooth
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Diagonal.mass_q
