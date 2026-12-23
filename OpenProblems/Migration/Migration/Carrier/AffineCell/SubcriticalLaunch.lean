import Migration.Carrier.AffineCell.ArcOrder
import Migration.Carrier.Departure.PrescribedExit

/-! # Start the global subcritical flow at an exact prescribed departure -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace AffineCell

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery
variable {r t P D a x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

open Smoothing
variable {V Z : ℝ → ℝ → ℂ} {z : ℂ} {u v : ℝ → ℝ → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℝ → ℝ → E}

variable {A : Slice} {γ : ℝ → ℂ}
open Modulation

variable (A)
def lifted := A.θ ∘ (change A).symm

theorem lifted_cycle : Function.Periodic (lifted A) period := fun x => by
  rw [lifted,Function.comp_apply,back_step]
  exact A.pt _

theorem lifted_d (x : ℝ) :
    HasDerivAt (lifted A) (radius A * A.k ((change A).symm x)) x := by
  apply ((A.dt _).comp x (back_d A x)).congr_deriv
  field_simp [(A.reg _).ne']

theorem lift_width : width (lifted A) = A.span := by
  let q := change A
  have k : q period = period := by
    change toArc A period = period
    simpa only [zero_add,toArc_zero] using toArc_step A 0
  have y : q 0 = 0 := change_zero _
  have f (x : ℝ) : q x ∈ cell ↔ x ∈ cell := by
    change 0 ≤ q x ∧ q x ≤ period ↔ 0 ≤ x ∧ x ≤ period
    exact and_congr (by rw [← q.le_iff_le (x:=0) (y:=x),y])
      (by rw [← q.le_iff_le (x:=x) (y:=period),k])
  have g (x : ℝ) : q.symm x ∈ cell ↔ x ∈ cell := by
    rw [← f,OrderIso.apply_symm_apply]
  unfold Slice.span width
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨x,y⟩,⟨i,j⟩,rfl⟩
    exact ⟨(q.symm x,q.symm y),⟨(g x).mpr i,(g y).mpr j⟩,rfl⟩
  rintro _ ⟨⟨x,y⟩,⟨i,j⟩,rfl⟩
  refine ⟨(q x,q y),⟨(f x).mpr i,(f y).mpr j⟩,?_⟩
  simp only [lifted,q,Function.comp_apply,OrderIso.symm_apply_apply]

theorem lift_energy : jetEn 1 (lifted A) / radius A / 2 = A.energy := by
  have k : (change A).symm period = period := by
    simpa only [zero_add,back_zero] using back_step A 0
  have c : Continuous (fun y => A.σ y * A.k y^2) := A.cs.mul (A.ck.pow 2)
  have d := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=period)
    (fun x _ => back_d A x)
    ((continuous_const.div (A.cs.comp (change A).symm.continuous)
      (fun _ => (A.reg _).ne')).continuousOn) c
  rw [back_zero,k] at d
  change _ = (∫ y in (0:ℝ)..period, A.σ y * A.k y^2)/2
  congr 1
  rw [jetEn,← intervalIntegral.integral_div,← d]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [iteratedDeriv_one,(lifted_d A x).deriv,Function.comp_apply]
  have := radius_pos A
  field_simp [(A.reg _).ne']

variable {A} (h : Draws A P γ)
include h

theorem Draws.back_velocity (x : ℝ) :
    HasDerivAt (γ ∘ (change A).symm) ((radius A:ℂ) * direction (lifted A x)) x := by
  apply ((h.vector _).scomp x (back_d A x)).congr_deriv
  rw [smul_smul,div_mul_cancel₀ _ (A.reg _).ne',Complex.real_smul]
  rfl

theorem Draws.chord_eq : chord (radius A) (lifted A) = (P:ℂ) := by
  have k : (change A).symm PhysicalModes.period = PhysicalModes.period := by
    simpa only [zero_add,back_zero] using back_step A 0
  have c : Continuous (fun x => (radius A:ℂ) * direction (lifted A x)) :=
    continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (A.ct.comp (change A).symm.continuous)).mul continuous_const))
  rw [chord,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => h.back_velocity x) (c.intervalIntegrable _ _),
    Function.comp_apply,Function.comp_apply,k,back_zero]
  have y := h.period 0
  rw [zero_add] at y
  rw [y,add_sub_cancel_left]

theorem Draws.basin (p : 0 < P) (i : A.span < π) (k : A.energy * P < barrier π) :
    Basin P (radius A) (lifted A) :=
  ⟨p,radius_pos A,h.chord_eq,(lift_width A).trans_lt i,by rw [lift_energy]; exact k⟩

end

/-! ## The exact prescribed departure is the initial trace of a global angle solution -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery
variable {r t P D a x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

open Smoothing
variable {V Z : ℝ → ℝ → ℂ} {z : ℂ} {u v : ℝ → ℝ → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℝ → ℝ → E}

variable {A : Slice} {γ : ℝ → ℂ}
open Modulation

/-- A global equal-speed orbit and the initial change of coordinates.
The first label is fixed to avoid a translation in the parameter. -/
structure Launch (P : ℝ) (γ : ℝ → ℂ) where
  motion : Run P
  q : ℝ ≃o ℝ
  smooth : ContDiff ℝ ∞ q
  positive : ∀ x, 0 < deriv q x
  anchor : q 0 = 0
  shift : ∀ x, q (x+period) = q x + period
  start : ∀ x, motion.curve (γ 0) 0 (q x) = γ x

theorem Draws.launch (h : Draws A P γ) (p : 0 < P)
    (i : A.span < π) (k : A.energy * P < barrier π) (s : ContDiff ℝ ∞ γ) :
    Nonempty (Launch P γ) := by
  have d := h.basin p i k
  have v : ContDiff ℝ ∞ (lifted A) :=
    (h.smooth_angle s).comp (back_smooth A (h.smooth_speed s))
  obtain ⟨B,c,e⟩ := d.start (lifted_cycle A) v
  have m := B.start (γ:=γ ∘ (change A).symm) (by rw [c,e]; exact h.back_velocity)
  rw [Function.comp_apply,back_zero] at m
  refine ⟨B,change A,h.smooth_change s,fun x => ?_,change_zero A,toArc_step A,fun x => ?_⟩
  · exact (div_pos (A.reg _) (radius_pos A)).trans_eq (toArc_d A x).deriv.symm
  rw [m,Function.comp_apply,OrderIso.symm_apply_apply]

open Departure

theorem launch (h : Ready γ) (s : ContDiff ℝ ∞ γ) : Nonempty (Launch step γ) := by
  obtain ⟨A,v,i,k⟩ := h
  exact Draws.launch v step_pos i k s

variable {B : Branch} {d : ℝ}

theorem branch_smooth (B : Branch) (m : |a| ≤ 1/4) (i : t ≤ 0) (x : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (B.trajectory a)) (t,x) := by
  have y : ContDiff ℝ ∞ (Branch.run a) := contDiff_const.mul
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have h := B.channel_smooth 0 _ (Strip.mem (Branch.run_band m i) x)
  have e : (fun u : ℝ × ℝ => B.displacement a u.1 u.2) =
      fun u => B.channel 0 (Branch.run a u.1,u.2) := by
    funext u
    rw [Branch.displacement,← Branch.run_square]
    rfl
  have v : ContDiffAt ℝ ∞ (fun u : ℝ × ℝ => B.displacement a u.1 u.2) (t,x) := by
    rw [e]
    exact h.comp (t,x) (f:=fun u : ℝ × ℝ => (Branch.run a u.1,u.2))
      ((y.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have n : ContDiff ℝ ∞ N := contDiff_const.mul T_smooth
  change ContDiffAt ℝ ∞ (fun u : ℝ × ℝ => B.trajectory a u.1 u.2) (t,x)
  simp only [Branch.trajectory_eq]
  exact (wave_smooth.contDiffAt.comp _ contDiffAt_snd).add
    ((n.contDiffAt.comp _ contDiffAt_snd).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _ v))

theorem prescribed_start (h : B.Matches d) :
    Nonempty (Launch step (B.trajectory (B.cut d) 0)) := by
  apply launch h.2.2.2.2.2
  rw [contDiff_iff_contDiffAt]
  intro x
  have m : |B.cut d| ≤ 1/4 := by rw [abs_of_pos h.1]; exact h.2.1
  exact (branch_smooth B m le_rfl x).comp x (f:=fun y => ((0:ℝ),y))
    (contDiffAt_const.prodMk contDiffAt_id)

theorem all_small (B : Branch) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), Nonempty (Launch step (B.trajectory (B.cut d) 0)) :=
  B.prescribed.mono fun _ k => prescribed_start k

end

end AffineCell

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.AffineCell.lift_width
#print axioms MigrationGeometry.Carrier.AffineCell.lift_energy
#print axioms MigrationGeometry.Carrier.AffineCell.Draws.chord_eq
#print axioms MigrationGeometry.Carrier.AffineCell.Draws.basin
#print axioms MigrationGeometry.Carrier.AffineCell.Draws.launch
#print axioms MigrationGeometry.Carrier.AffineCell.launch
#print axioms MigrationGeometry.Carrier.AffineCell.branch_smooth
#print axioms MigrationGeometry.Carrier.AffineCell.prescribed_start
#print axioms MigrationGeometry.Carrier.AffineCell.all_small
