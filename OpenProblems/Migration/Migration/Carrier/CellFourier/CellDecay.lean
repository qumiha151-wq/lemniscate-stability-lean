import Migration.Carrier.Assembly.PerturbedInverse

/-! # Uniform two-variable Fourier decay for smooth periodic coefficients on a slab -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace CellFourier

section

open Frequency Evolution Modulation
variable {J : Set ℝ} {δ e x t a : ℝ} {F : CellPoint → ℂ}
  {l m n : ℤ} {j k : ℕ}

variable (h : Coefficient J δ F) (c : IsCompact J) (v : e ∈ Icc (-δ) δ) (b : e ≠ 0)
  (u : t ∈ J)

def fastD (F : CellPoint → ℂ) (p : CellPoint) := fderiv ℝ F p (0,1,0,0)
def slowD (F : CellPoint → ℂ) (p : CellPoint) := fderiv ℝ F p (0,0,0,1)

include h v u

theorem fast_direction (a x : ℝ) :
    HasDerivAt (fun y => F (e,y,t,a)) (fastD F (e,x,t,a)) x := by
  have d := (h.smooth (e,x,t,a) ⟨v,u⟩).differentiableAt (by simp)
  have r := (hasDerivAt_const x e).prodMk ((hasDerivAt_id' x).prodMk
    ((hasDerivAt_const x t).prodMk (hasDerivAt_const x a)))
  exact d.hasFDerivAt.comp_hasDerivAt x r

theorem slow_direction (x a : ℝ) :
    HasDerivAt (fun y => F (e,x,t,y)) (slowD F (e,x,t,a)) a := by
  have d := (h.smooth (e,x,t,a) ⟨v,u⟩).differentiableAt (by simp)
  have r := (hasDerivAt_const a e).prodMk ((hasDerivAt_const a x).prodMk
    ((hasDerivAt_const a t).prodMk (hasDerivAt_id' a)))
  exact d.hasFDerivAt.comp_hasDerivAt a r

theorem joint_continuous :
    Continuous (fun p : ℝ × ℝ => F (e,p.2,t,p.1)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (h.smooth (e,p.2,t,p.1) ⟨v,u⟩).continuousAt.comp
    (f:=fun z : ℝ × ℝ => (e,z.2,t,z.1)) (by fun_prop)

end

/-! ## Both cell derivatives inherit uniform smoothness and both periods -/

section

open Frequency Evolution Modulation
variable {J : Set ℝ} {δ e x t a : ℝ} {F : CellPoint → ℂ}
  {l m n : ℤ} {j k : ℕ}

variable (h : Coefficient J δ F) (c : IsCompact J) (v : e ∈ Icc (-δ) δ) (b : e ≠ 0)
  (u : t ∈ J)

theorem period_of_derivative {f g : ℝ → ℂ} (a : Function.Periodic f (2*π))
    (d : ∀ x, HasDerivAt f (g x) x) : Function.Periodic g (2*π) :=
  cyclic_zero.mp ((cyclic_zero.mpr a).derivative d)

include h c

theorem fast_coefficient : Coefficient J δ (fastD F) := by
  have s : ∀ p ∈ region J δ, ContDiffAt ℝ ∞ (fastD F) p := fun p hp =>
    ((h.smooth p hp).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  refine ⟨s,compact_jets (isCompact_Icc.prod (compact_box c)) (fun p hp => s p ⟨hp.1,hp.2.2.1⟩),?_,?_⟩
  · intro e v b t u a
    exact period_of_derivative (h.fast e v b t u a) (fast_direction h v u a)
  intro e v b t u x a
  have r : (fun y => F (e,y,t,a+2*π)) = (fun y => F (e,y,t,a)) :=
    funext fun y => h.slow e v b t u y a
  have m := fast_direction h v u (a+2*π) x
  rw [r] at m
  exact m.unique (fast_direction h v u a x)

theorem slow_coefficient : Coefficient J δ (slowD F) := by
  have s : ∀ p ∈ region J δ, ContDiffAt ℝ ∞ (slowD F) p := fun p hp =>
    ((h.smooth p hp).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  refine ⟨s,compact_jets (isCompact_Icc.prod (compact_box c)) (fun p hp => s p ⟨hp.1,hp.2.2.1⟩),?_,?_⟩
  · intro e v b t u a x
    have r : (fun y => F (e,x+2*π,t,y)) = (fun y => F (e,x,t,y)) :=
      funext fun y => h.fast e v b t u y x
    have m := slow_direction h v u (x+2*π) a
    rw [r] at m
    exact m.unique (slow_direction h v u x a)
  intro e v b t u x
  exact period_of_derivative (h.slow e v b t u x) (slow_direction h v u x)

end

/-! ## Independent polynomial weights in the two Fourier indices -/

section

open Frequency Evolution Modulation
variable {J : Set ℝ} {δ e x t a : ℝ} {F : CellPoint → ℂ}
  {l m n : ℤ} {j k : ℕ}

variable (h : Coefficient J δ F) (c : IsCompact J) (v : e ∈ Icc (-δ) δ) (b : e ≠ 0)
  (u : t ∈ J)

def inner (F : CellPoint → ℂ) (e t : ℝ) (l : ℤ) (a : ℝ) :=
  cf 0 (fun x => F (e,x,t,a)) l

def coeff (F : CellPoint → ℂ) (e t : ℝ) (m l : ℤ) := cf 0 (inner F e t l) m

include h v u

theorem inner_cont (l : ℤ) : Continuous (inner F e t l) :=
  cf_continuous (joint_continuous h v u) l

include b in
theorem inner_period (l : ℤ) : Frequency.Cyclic (inner F e t l) := by
  intro a
  unfold inner
  exact congrArg (fun f => cf 0 f l) (funext fun x => h.slow e v b t u x a)

include c in
theorem inner_d (l : ℤ) (a : ℝ) :
    HasDerivAt (inner F e t l) (inner (slowD F) e t l a) a :=
  cf_parameter (joint_continuous h v u) (joint_continuous (slow_coefficient h c) v u)
    (fun y x => slow_direction h v u x y) l a

omit v u
include c

theorem inner_decay (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ e ∈ Icc (-δ) δ, e ≠ 0 → ∀ t ∈ J, ∀ l a,
      wt l ^ k * ‖inner F e t l a‖ ≤ C := by
  induction k generalizing F with
  | zero =>
    obtain ⟨C,r,m⟩ := h.bound
    refine ⟨C,r,fun e v b t u l a => ?_⟩
    rw [pow_zero,one_mul]
    exact cf_bound (fun x _ => m (e,x,t,a) ⟨v,u⟩ b) _ _
  | succ k ih =>
    have p := fast_coefficient h c
    obtain ⟨C,r,m⟩ := ih h
    obtain ⟨D,s,n⟩ := ih p
    refine ⟨C+D,add_pos r s,fun e v b t u l a => ?_⟩
    rw [pow_succ,mul_assoc,inner,weight_step (h.fast e v b t u a)
      (fast_direction h v u a) (continuous_iff_continuousAt.mpr fun x =>
        (fast_direction p v u a x).continuousAt),mul_add]
    exact add_le_add (m e v b t u l a) (n e v b t u l a)

theorem coeff_decay (j k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ e ∈ Icc (-δ) δ, e ≠ 0 → ∀ t ∈ J, ∀ m l,
      wt m ^ j * (wt l ^ k * ‖coeff F e t m l‖) ≤ C := by
  induction j generalizing F with
  | zero =>
    obtain ⟨C,r,m⟩ := inner_decay h c k
    refine ⟨C,r,fun e v b t u i l => ?_⟩
    rw [pow_zero,one_mul,mul_comm,← le_div_iff₀ (pow_pos (wt_pos _) _)]
    exact cf_bound (fun a _ => (le_div_iff₀ (pow_pos (wt_pos _) _)).mpr
      ((mul_comm _ _).trans_le (m e v b t u l a))) _ _
  | succ j ih =>
    have p := slow_coefficient h c
    obtain ⟨C,r,m⟩ := ih h
    obtain ⟨D,s,n⟩ := ih p
    refine ⟨C+D,add_pos r s,fun e v b t u i l => ?_⟩
    rw [pow_succ,mul_assoc,mul_left_comm (wt i),coeff,
      weight_step (inner_period h v b u l) (inner_d h c v u l) (inner_cont p v u l),mul_add,mul_add]
    exact add_le_add (m e v b t u i l) (n e v b t u i l)

end

end CellFourier

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.CellFourier.fast_direction
#print axioms MigrationGeometry.Carrier.CellFourier.slow_direction
#print axioms MigrationGeometry.Carrier.CellFourier.fast_coefficient
#print axioms MigrationGeometry.Carrier.CellFourier.slow_coefficient
#print axioms MigrationGeometry.Carrier.CellFourier.inner_d
#print axioms MigrationGeometry.Carrier.CellFourier.coeff_decay
