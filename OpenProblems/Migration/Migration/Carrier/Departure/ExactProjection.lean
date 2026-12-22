import Migration.Carrier.Departure.AncientDecay
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Exact prescription of the terminal unstable projection -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Departure

section
open Frequency CellFourier Modulation Modulation.Vertical
namespace Branch
variable (A : Branch) (i : Fin 6) (z : Parameters)
open Strip
variable {a t : ℝ}

theorem shape_error (p : a ∈ band) (h : 0 < a) (x : ℝ) :
    |A.shape (a,x) - A.δ * A.V.v x| ≤ a^2 * (cost A.j * ‖A.X‖) := by
  let u : Amplitude := ⟨a^2,sq_pos_of_pos h,(square_bound p).le⟩
  have e := A.split_channel 0 (a,x) (mem p x)
  rw [A.shape_value (a,x) (mem p x)] at e
  change a^2 * A.shape (a,x) = a^2*A.δ*A.V.v x + higher A.D A.j A.X 0 (a^2) x at e
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h)
  rw [← abs_of_pos (sq_pos_of_pos h),← abs_mul,mul_sub,e,← mul_assoc,
    add_sub_cancel_left,abs_of_pos (sq_pos_of_pos h),← mul_assoc,← pow_two]
  exact higher_size A.D A.j A.X 0 x u

theorem shape_zero (x : ℝ) : A.shape (0,x) = A.δ*A.V.v x := by
  have c : ContinuousAt (fun a => A.shape (a,x)) (0:ℝ) :=
    (A.shape_regular.smooth (0,x) (mem center x)).continuousAt.comp
      (x:=0) (f:=fun a => (a,x)) (continuousAt_id.prodMk continuousAt_const)
  apply tendsto_nhds_unique (c.continuousWithinAt (s:=Ioi 0)).tendsto
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have l : Tendsto (fun a : ℝ => a^2*(cost A.j*‖A.X‖)) (𝓝[>] 0) (𝓝 0) := by
    have d : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using! (d.pow 2).mul_const (cost A.j*‖A.X‖)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ l
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds center)]
    with a p h
  rw [Real.norm_eq_abs]
  exact A.shape_error h p x

end Branch

end

/-! ## Recovering the exact terminal projection from a smooth positive factor -/

section
open Frequency CellFourier Modulation Modulation.Vertical
namespace Branch
variable (A : Branch) (i : Fin 6) (z : Parameters)
open Strip
variable {a t : ℝ}

def weightRead (A : Branch) (a : ℝ) := moment A.V.v (fun x => A.shape (a,x))

theorem weightRead_zero : A.weightRead 0 = A.δ := by
  unfold weightRead moment prim
  simp_rw [A.shape_zero,← mul_assoc,mul_comm _ A.δ,mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  change A.δ * mass A.V.v = _
  rw [A.unit,mul_one]

theorem weightRead_smooth (p : a ∈ band) : ContDiffAt ℝ ∞ A.weightRead a := by
  let H := fun z : ℝ × ℝ => A.V.v (2*π*z.2) * A.shape (z.1,2*π*z.2)
  have h : ContDiffAt ℝ ∞ (Evolution.unitAvg H) a := by
    apply Segment.average_smooth
    intro t _
    have l : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => 2*π*z.2) (a,t) :=
      contDiffAt_const.mul contDiffAt_snd
    exact (A.negative.smooth.contDiffAt.comp (a,t) l).mul
      ((A.shape_regular.smooth _ (mem p (2*π*t))).comp (a,t) (contDiffAt_fst.prodMk l))
  have e : A.weightRead = fun a => 2*π * Evolution.unitAvg H a := by
    funext b
    rw [Evolution.unitAvg_interval]
    have j := intervalIntegral.integral_comp_mul_left
      (a:=0) (b:=1) (fun x => A.V.v x * A.shape (b,x)) period_pos.ne'
    simp only [mul_zero,mul_one,smul_eq_mul] at j
    unfold H weightRead moment prim
    rw [j,mul_inv_cancel_left₀ period_pos.ne']
  rw [e]
  exact contDiffAt_const.mul h

theorem projection (p : a ∈ band) :
    moment A.V.v (A.displacement a 0) = a^2 * A.weightRead a := by
  have h : (A.displacement a 0) = fun x => a^2 * A.shape (a,x) := by
    funext x
    have e : run a 0 = a := by simp [run]
    rw [A.displacement_eq (by rwa [e] : run a 0 ∈ band),measured,e]
  rw [h,weightRead,moment,moment,prim,prim,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ => mul_left_comm _ _ _

end Branch

end

/-! ## A smooth local coordinate given by the signed square root of the projection -/

section
open Frequency CellFourier Modulation Modulation.Vertical
namespace Branch
variable (A : Branch) (i : Fin 6) (z : Parameters)
open Strip
variable {a t : ℝ}

def signed (A : Branch) (a : ℝ) := a * √(A.weightRead a)
@[simp] theorem signed_zero : A.signed 0 = 0 := by simp [signed]

theorem signed_smooth : ContDiffAt ℝ ∞ A.signed 0 :=
  contDiffAt_id.mul ((A.weightRead_smooth center).sqrt (by rw [A.weightRead_zero]; exact A.pos.ne'))

theorem signed_d : HasDerivAt A.signed (√A.δ) 0 := by
  have s := (A.weightRead_smooth center).sqrt
    (by rw [A.weightRead_zero]; exact A.pos.ne')
  exact ((hasDerivAt_id' (0:ℝ)).mul (s.differentiableAt (by simp)).hasDerivAt).congr_deriv
    (by simp [A.weightRead_zero])

theorem coordinate :
    ∃ g : ℝ → ℝ, g 0 = 0 ∧ ContDiffAt ℝ ∞ g 0 ∧
      (∀ᶠ y in 𝓝 (0:ℝ), A.signed (g y) = y) ∧
      (∀ᶠ a in 𝓝 (0:ℝ), g (A.signed a) = a) := by
  let L : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x => x * √A.δ
      invFun := fun x => x / √A.δ
      left_inv := fun x => mul_div_cancel_right₀ x (Real.sqrt_pos_of_pos A.pos).ne'
      right_inv := fun x => div_mul_cancel₀ x (Real.sqrt_pos_of_pos A.pos).ne'
      map_add' := fun x y => add_mul x y _
      map_smul' := fun x y => mul_assoc x y _
      continuous_toFun := continuous_id.mul continuous_const
      continuous_invFun := continuous_id.div_const _ }
  have v : HasFDerivAt A.signed (L : ℝ →L[ℝ] ℝ) 0 := by
    rw [show (L : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ (√A.δ) by
      apply ContinuousLinearMap.ext; intro x; rfl]
    exact A.signed_d.hasFDerivAt
  have n : (∞:ℕ∞ω) ≠ 0 := by simp
  have d := A.signed_smooth.hasStrictFDerivAt' v n
  refine ⟨A.signed_smooth.localInverse v n,?_,?_,?_,d.eventually_left_inverse⟩
  · simpa only [signed_zero] using A.signed_smooth.localInverse_apply_image v n
  · simpa only [signed_zero] using A.signed_smooth.to_localInverse v n
  simpa only [signed_zero] using! d.eventually_right_inverse

end Branch

end

/-! ## A common ancient history with exactly prescribed terminal projection -/

section
open Frequency CellFourier Modulation Modulation.Vertical
namespace Branch
variable (A : Branch) (i : Fin 6) (z : Parameters)
open Strip
variable {a t : ℝ}

def cut (A : Branch) (d : ℝ) := A.coordinate.choose (√d)

theorem cut_zero : A.cut 0 = 0 := by
  rw [cut,Real.sqrt_zero,A.coordinate.choose_spec.1]

theorem cut_cont : ContinuousAt A.cut 0 :=
  A.coordinate.choose_spec.2.1.continuousAt.comp_of_eq
    (Real.continuous_sqrt.continuousAt) (by simp)

theorem signed_cut : ∀ᶠ d in 𝓝 (0:ℝ), A.signed (A.cut d) = √d := by
  have l : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
    simpa using Real.continuous_sqrt.continuousAt (x:=(0:ℝ)) |>.tendsto
  exact l.eventually A.coordinate.choose_spec.2.2.1

theorem cut_limit : Tendsto A.cut (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have c := A.cut_cont.tendsto
    rw [A.cut_zero] at c
    exact c.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,A.signed_cut.filter_mono nhdsWithin_le_nhds]
    with d p e
  have a := Real.sqrt_pos_of_pos (show 0 < d from p)
  rw [← e,signed] at a
  exact pos_of_mul_pos_left a (Real.sqrt_nonneg _)

def Matches (A : Branch) (d : ℝ) :=
  0 < A.cut d ∧ A.cut d ≤ 1/4 ∧ A.δ/2*(A.cut d)^2 ≤ d ∧
  moment A.V.v (A.displacement (A.cut d) 0) = d ∧
  (∀ t ≤ (0:ℝ), CellLaw (A.trajectory (A.cut d)) t) ∧
  Ready (A.trajectory (A.cut d) 0)

theorem prescribed : ∀ᶠ d in 𝓝[>] (0:ℝ), A.Matches d := by
  have e : ∀ᶠ a in 𝓝[>] (0:ℝ), A.δ/2 < A.weightRead a :=
    (((A.weightRead_smooth center).continuousAt).eventually
      (lt_mem_nhds (show A.δ/2 < A.weightRead 0 by rw [A.weightRead_zero]; linarith [A.pos]))).filter_mono
        nhdsWithin_le_nhds
  have b : ∀ᶠ a in 𝓝[>] (0:ℝ), a < 1/4 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))
  filter_upwards [A.cut_limit.eventually (eventually_mem_nhdsWithin.and
      (b.and (e.and A.enters))),A.signed_cut.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with d h r v
  obtain ⟨(p : 0 < A.cut d),l,w,u⟩ := h
  have f : A.cut d ∈ band := ⟨by linarith,by linarith⟩
  have m : A.cut d ^ 2 * A.weightRead (A.cut d) = d := by
    have j : A.signed (A.cut d) ^ 2 = (√d)^2 := congrArg (fun s => s^2) r
    rw [signed,mul_pow,Real.sq_sqrt (show 0 ≤ A.weightRead (A.cut d) by linarith [A.pos]),
      Real.sq_sqrt (show 0 < d from v).le] at j
    exact j
  exact ⟨p,l.le,(mul_comm _ _).trans_le
    ((mul_le_mul_of_nonneg_left w.le (sq_nonneg _)).trans_eq m),
    (A.projection f).trans m,fun _ k => A.trajectory_law p l.le k,u⟩

end Branch

end

end Departure

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Departure.Branch.shape_zero
#print axioms MigrationGeometry.Carrier.Departure.Branch.projection
#print axioms MigrationGeometry.Carrier.Departure.Branch.weightRead_smooth
#print axioms MigrationGeometry.Carrier.Departure.Branch.coordinate
#print axioms MigrationGeometry.Carrier.Departure.Branch.cut_limit
#print axioms MigrationGeometry.Carrier.Departure.Branch.prescribed
