import Migration.Carrier.Departure.PeriodicFactor

/-! # All mixed derivatives along one past orbit decay at the exact linear rate -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Departure

section
namespace Strip
variable {F G : Parameters → ℝ} {z : Parameters} {a x t : ℝ}

open Branch

def measured (F : Parameters → ℝ) (a t x : ℝ) := Branch.run a t ^2 * F (Branch.run a t,x)

variable (u : Regular F)
include u

theorem Regular.measured_d (p : Branch.run a t ∈ band) (x : ℝ) :
    HasDerivAt (fun s => measured F a s x) (measured (evolve F) a t x) t := by
  have e := (u.amplitude_d (mem p x)).comp t (Branch.run_d a t)
  apply ((square_run_d a t).mul e).congr_deriv
  simp only [Function.comp_apply,measured,evolve]
  ring

theorem Regular.measured_time (i : ℕ) (a x : ℝ) :
    ∀ t, Branch.run a t ∈ band →
      iteratedDeriv i (fun s => measured F a s x) t = measured (evolve^[i] F) a t x := by
  induction i with
  | zero => intro t _; rw [iteratedDeriv_zero]; rfl
  | succ i ih =>
    intro t p
    have q : ∀ᶠ s in 𝓝 t, Branch.run a s ∈ band :=
      (Branch.run_d a t).continuousAt.eventually (isOpen_Ioo.mem_nhds p)
    rw [iteratedDeriv_succ,Function.iterate_succ_apply']
    exact (Filter.EventuallyEq.deriv_eq (f:=fun s => measured (evolve^[i] F) a s x)
      (q.mono ih)).trans (((u.iter evolve Regular.timeRegular i).measured_d p x).deriv)

theorem Regular.measured_space (p : Branch.run a t ∈ band) (j : ℕ) :
    iteratedDeriv j (measured F a t) = measured (dx^[j] F) a t := by
  induction j with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ i ih =>
    rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
    funext x
    exact (((u.iter dx Regular.spaceRegular i).space p x).const_mul _).deriv

theorem Regular.measured_mixed (p : Branch.run a t ∈ band) (i j : ℕ) :
    iteratedDeriv j (fun x => iteratedDeriv i (fun s => measured F a s x) t) =
      measured (dx^[j] (evolve^[i] F)) a t := by
  simp_rw [fun x => u.measured_time i a x t p]
  exact (u.iter evolve Regular.timeRegular i).measured_space p j

end Strip

end

/-! ## The same profile now has an exact smooth factor at zero amplitude -/

section
open Frequency CellFourier Modulation Modulation.Vertical
namespace Branch
variable (A : Branch) (i : Fin 6) (z : Parameters)
open Strip
variable {a t : ℝ}

def shape (A : Branch) := reduced (A.channel 0)

theorem even_height (a x : ℝ) : A.channel 0 (-a,x) = A.channel 0 (a,x) := by
  change (profile A.D A.j A.V A.δ A.X ((-a)^2)).v x = _
  rw [neg_sq]
  rfl

theorem periodic_height : Regular (A.channel 0) :=
  ⟨A.channel_smooth 0,fun a _ => profile_period A.D A.j A.X (a^2) A.negative A.δ⟩

theorem shape_regular : Regular A.shape := A.periodic_height.reduced

theorem shape_value (p : z ∈ domain) : A.channel 0 z = z.1^2 * A.shape z :=
  square_factor A.periodic_height A.even_height (A.channel_zero 0) p

def displacement (A : Branch) (a t x : ℝ) :=
  (profile A.D A.j A.V A.δ A.X (clock (a^2) t)).v x

theorem run_square (a t : ℝ) : run a t ^ 2 = clock (a^2) t := by
  rw [run,mul_pow,pow_two (exp _),← exp_add,clock]
  ring_nf

theorem displacement_eq (p : run a t ∈ band) (x : ℝ) :
    A.displacement a t x = measured A.shape a t x := by
  rw [displacement,← run_square]
  exact A.shape_value (run a t,x) (mem p x)

theorem mixed (p : run a t ∈ band) (k l : ℕ) :
    iteratedDeriv l (fun x => iteratedDeriv k (fun s => A.displacement a s x) t) =
      measured (dx^[l] (evolve^[k] A.shape)) a t := by
  have e (x : ℝ) :
      (fun s => A.displacement a s x) =ᶠ[𝓝 t] fun s => measured A.shape a s x :=
    ((run_d a t).continuousAt.eventually (isOpen_Ioo.mem_nhds p)).mono
      (fun _ q => A.displacement_eq q x)
  simp_rw [fun x => (e x).iteratedDeriv_eq k]
  exact A.shape_regular.measured_mixed p k l

end Branch

end

/-! ## Uniform mixed estimates on the entire past half-line -/

section
open Frequency CellFourier Modulation Modulation.Vertical
namespace Branch
variable (A : Branch) (i : Fin 6) (z : Parameters)
open Strip
variable {a t : ℝ}

theorem run_small (h : |a| ≤ 1/4) (p : t ≤ 0) : run a t ∈ Icc (-(1/4:ℝ)) (1/4) := by
  apply abs_le.mp
  rw [run,abs_mul,abs_of_pos (exp_pos _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (div_nonneg growth_pos.le two_pos.le) p))).trans h

theorem run_band (h : |a| ≤ 1/4) (p : t ≤ 0) : run a t ∈ band :=
  ⟨lt_of_lt_of_le (by norm_num) (run_small h p).1,
    lt_of_le_of_lt (run_small h p).2 (by norm_num)⟩

theorem decay (k l : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ a : ℝ, |a| ≤ 1/4 → ∀ t ≤ (0:ℝ), ∀ x : ℝ,
      |iteratedDeriv l (fun y => iteratedDeriv k (fun s => A.displacement a s y) t) x| ≤
        C*a^2*exp (growth*t) := by
  obtain ⟨C,u,h⟩ := (A.shape_regular.mixed k l).uniform
  refine ⟨C,u,fun a p t b x => ?_⟩
  rw [A.mixed (run_band p b),measured,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (h _ (run_small p b) x) (sq_nonneg _)).trans ?_
  rw [run_square,clock]
  exact le_of_eq (by ring)

def trajectory (A : Branch) (a : ℝ) := history A.D A.j A.V A.δ A.X (clock (a^2))

theorem trajectory_eq (a t x : ℝ) :
    A.trajectory a t x = wave x + N x*(A.displacement a t x:ℂ) := by
  simp [trajectory,history,cell,moving,dressed,displacement]

theorem trajectory_law (l : 0 < a) (h : a ≤ 1/4) (p : t ≤ 0) :
    CellLaw (A.trajectory a) t :=
  A.law.ancient A.negative ⟨sq_pos_of_pos l,by nlinarith⟩ p

theorem enters : ∀ᶠ a in 𝓝[>] (0:ℝ), Ready (A.trajectory a 0) := by
  have r : Tendsto (fun a : ℝ => a^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using! ((continuous_id.pow 2).continuousWithinAt
        (s:=Ioi (0:ℝ)) (x:=0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with b h
    exact sq_pos_of_pos (show 0 < b from h)
  exact r.eventually (ready_clock A.negative A.D A.j A.X A.side A.pos)

end Branch

end

end Departure

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Departure.Strip.Regular.measured_mixed
#print axioms MigrationGeometry.Carrier.Departure.Branch.shape_value
#print axioms MigrationGeometry.Carrier.Departure.Branch.mixed
#print axioms MigrationGeometry.Carrier.Departure.Branch.decay
#print axioms MigrationGeometry.Carrier.Departure.Branch.trajectory_law
#print axioms MigrationGeometry.Carrier.Departure.Branch.enters
