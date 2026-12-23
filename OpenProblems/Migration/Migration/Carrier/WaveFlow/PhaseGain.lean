import Migration.Carrier.WaveFlow.PeriodicPhase

/-! # The cubic phase gain from the quadratic response and the universal identity -/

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
namespace Auxiliary

variable {F G : Waves} {H : Data}

abbrev base := balance 0 0
abbrev response := density base.2

theorem base_balance : balanced 0 base := balance_iff.mp (balance_zero _).symm

theorem first_slope (x : ℝ) (ht : 0≤t) :
    jet 1 t x (path 0 base.1) = Drift.Profile.exampleCell.z t x := by
  simp only [path,Law.profile,zero_smul,add_zero]
  exact early_one x ht

theorem first_bend (x : ℝ) (ht : 0≤t) :
    jet 2 t x (path 0 base.1) = Drift.Profile.exampleCell.u t 0 x := by
  simp only [path,Law.profile,zero_smul,add_zero]
  exact early_two x ht

theorem current_value (x : ℝ) (ht : 0≤t) :
    view t x base.2 = -2 * Drift.Profile.exampleCell.z t x *
      Drift.Profile.exampleCell.u t 0 x := by
  have h := base_balance.second_eq x ht
  simp only [first_slope x ht,first_bend x ht,zero_mul,add_zero,one_pow,one_mul] at h
  linear_combination h

theorem source_value (x : ℝ) (ht : 0≤t) :
    view t x base.1 =
      2 * (view t x response - Drift.Profile.exampleCell.z t x ^ 2) *
        Drift.Profile.exampleCell.u t 0 x := by
  have h := base_balance.first x ht
  simp only [num,first_slope x ht,first_bend x ht,zero_mul,add_zero,one_pow,one_mul] at h
  unfold response
  linear_combination h

theorem response_time (x : ℝ) (ht : 0<t) :
    HasDerivAt (fun y => view y x response)
      (-jet 2 t x response + 2 * Drift.Profile.exampleCell.u t 0 x ^ 2 +
        2 * Drift.Profile.exampleCell.z t x * Drift.Profile.exampleCell.ux t 0 x) t := by
  let c := Drift.Profile.exampleCell
  have e := jet_deriv 0 t x base.2
  have k : (fun y => jet 0 t y base.2) = fun y => -2 * c.z t y * c.u t 0 y :=
    funext fun y => current_value y ht.le
  rw [k] at e
  have r := ((c.slice t ht.le).dz x).const_mul (-2)
  have d := e.unique (r.mul ((c.spatial t 0 ht.le le_rfl).d0 x))
  apply (density_time base.2 0 x ht).congr_deriv
  rw [d]
  simp only [show 0+2 = (2:ℕ) from rfl,response,c]
  ring

theorem response_space (t : ℝ) (ht : 0≤t) :
    Drift.DensitySlice (2*π) (Drift.Profile.exampleCell.u t 0)
      (Drift.Profile.exampleCell.z t) (fun x => view t x response)
      (fun x => jet 1 t x response) (fun x => jet 2 t x response) :=
  ⟨(Drift.Profile.exampleCell.slice t ht).dz,fun x => jet_deriv 0 t x response,
    fun x => jet_deriv 1 t x response,slice_jet ..,(Drift.Profile.exampleCell.slice t ht).pz,
    jet_cycle 0 _ _,jet_cycle 1 _ _⟩

end Auxiliary

end

/-! ## The intrinsic factor of two for the actual cubic coefficients -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Auxiliary

variable {F G : Waves} {H : Data}

open Drift.Profile

/-- Keep the two-time linear field and use the quadratic response of the
actual nonlinear solution for the density. No uniqueness theorem is needed. -/
def coupledCell : Drift.Cell := {
  exampleCell with
  v := fun t x => view t x response
  vx := fun t x => jet 1 t x response
  vxx := fun t x => jet 2 t x response
  slice := response_space
  backward := fun _ ht x => response_time x ht
  cv := joint_jet 0 response
  cvxx := joint_jet 2 response
  C := exampleCell.C + ‖response‖
  nonneg := add_nonneg exampleCell.nonneg (norm_nonneg _)
  bu := fun t s ht hs x => (exampleCell.bu t s ht hs x).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (Real.exp_pos _).le)
      (Real.exp_pos _).le)
  bxx := fun t s ht hs x => (exampleCell.bxx t s ht hs x).trans
    (le_add_of_nonneg_right (norm_nonneg _))
  b4 := fun t s ht hs x => (exampleCell.b4 t s ht hs x).trans
    (le_add_of_nonneg_right (norm_nonneg _))
  bv := fun t _ x => (view_bound t x response).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (fall_le _)).trans
      (le_add_of_nonneg_left exampleCell.nonneg)) }

theorem mean_source (ht : 0≤t) : mean base.1 t = 2 * coupledCell.early t := by
  change mean base.1 t = 2 * Drift.avg (2*π)
    (fun x => (view t x response - exampleCell.z t x ^ 2) * exampleCell.u t 0 x)
  rw [mean,←Drift.avg_smul]
  apply congrArg (Drift.avg (2*π))
  funext x
  rw [source_value x ht,mul_assoc]

theorem early_integral : offset base.1 = coupledCell.P₃ := by
  have h := Law.translation (L:=.heat) (by decide) base.1
  have d : Drift.mass (mean base.1) = 2*Drift.mass coupledCell.early := by
    rw [←Drift.mass_smul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => mean_source (le_of_lt ht)
  rw [d] at h
  rw [offset,Drift.Cell.P₃]
  linarith only [h]

theorem cubic_ratio : offset base.1 = -2 * Graph.shift (Graph.source 0 0) := by
  rw [early_integral,coupledCell.factor_two,Graph.cubic_shift]
  exact congrArg (fun r : ℝ => -2*r) example_drift.2.1

theorem cubic_offset : offset base.1 = 1/6 := by
  rw [cubic_ratio,Graph.cubic_shift]
  norm_num

theorem offset_bound (H : Data) :
    |offset H.1 - 1/6| ≤ 2 * ‖H-base‖ := by
  rw [← cubic_offset,offset,offset,← map_sub,← map_sub]
  exact (view_bound ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (fall_le _)).trans
    ((Law.heat.lift_bound (Nat.zero_le _) _).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le (H-base)) zero_le_two)))

end Auxiliary

end

/-! ## Uniform phase estimates with an analytic odd terminal height -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Auxiliary

variable {F G : Waves} {H : Data}

def terminalHeight (a : ℝ) (H : Data) := Drift.avg (2*π) (P a H 0)

theorem terminal_error (a : ℝ) (H : Data) :
    |terminalHeight a H - a^3/6| ≤ |a|^3 * (2 * ‖H-base‖) := by
  rw [terminalHeight,terminal_mean,show a^3 * offset H.1 - a^3/6 =
    a^3 * (offset H.1 - 1/6) by ring,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left (offset_bound H) (by positivity)

theorem terminal_analytic {K : ℝ → Data} (h : ContDiffAt ℝ ω K (a^2)) :
    ContDiffAt ℝ ω (fun r => terminalHeight r (K (r^2))) a := by
  simp only [terminalHeight,terminal_mean,offset]
  have d : ContDiffAt ℝ ω (fun r : ℝ => K (r^2)) a := h.comp a (f:=fun r : ℝ => r^2) (contDiffAt_id.pow 2)
  exact (contDiffAt_id.pow 3).mul ((view 0 0).contDiff.contDiffAt.comp a
    (Law.heat.run.contDiff.contDiffAt.comp a d.fst))

theorem odd_terminal (K : ℝ → Data) (a : ℝ) :
    terminalHeight (-a) (K ((-a)^2)) = - terminalHeight a (K (a^2)) := by
  rw [terminalHeight,terminalHeight,terminal_mean,terminal_mean,neg_sq]
  ring

structure Estimates (a C : ℝ) (H : Data) : Prop where
  law : Cell a H
  size : ‖path (a^2) H.1‖ ≤ C
  densitySize : ‖density H.2‖ ≤ C
  forcing : ‖H-base‖ ≤ C/2 * |a|^2

theorem uniform :
    ∃ (K : ℝ → Data) (δ C : ℝ), 0<δ ∧ 0<C ∧ K 0 = base ∧
      ∀ a : ℝ, |a|≤δ → ContDiffAt ℝ ω K (a^2) ∧ Estimates a C (K (a^2)) := by
  obtain ⟨K,h,d,e⟩ := branch
  obtain ⟨R,r,b⟩ := analytic_error d
  let U := fun z => path z (K z).1
  let W := fun z => density (K z).2
  have p : ContinuousAt U 0 := (Law.heat.profile_smooth (by decide) d.fst).continuousAt
  have v : ContinuousAt W 0 := density.continuous.continuousAt.comp d.continuousAt.snd
  let C := 2*R + ‖U 0‖ + ‖W 0‖ + 1
  have cp : 0<C := by unfold C; positivity
  have m : ∀ᶠ z in 𝓝 (0:ℝ), ContDiffAt ℝ ω K z ∧ balanced z (K z) ∧
      ‖U z‖ ≤ C ∧ ‖W z‖ ≤ C ∧ ‖K z-base‖ ≤ C/2 * |z| := by
    filter_upwards [d.eventually (by simp),e,norm_near p,norm_near v,b] with z k g u w f
    refine ⟨k,g,u.trans ?_,w.trans ?_,?_⟩
    · unfold C; linarith [norm_nonneg (W 0)]
    · unfold C; linarith [norm_nonneg (U 0)]
    rw [h] at f
    exact f.trans (mul_le_mul_of_nonneg_right
      (by unfold C; linarith [norm_nonneg (U 0),norm_nonneg (W 0)]) (abs_nonneg _))
  obtain ⟨δ,hδ,q⟩ := uniform_square m
  refine ⟨K,δ,C,hδ,cp,h,fun a ha => ?_⟩
  obtain ⟨l,i,j,k,f⟩ := q a ha
  rw [abs_pow] at f
  exact ⟨l,i.cell,j,k,f⟩

namespace Estimates
variable {C : ℝ}

theorem fifth (h : Estimates a C H) :
    |terminalHeight a H - a^3/6| ≤ C * |a|^5 := by
  apply (terminal_error a H).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.forcing zero_le_two)
    (by positivity : 0≤ |a|^3)).trans_eq
  ring

theorem P_bound (h : Estimates a C H) (hr : r≤0) (x : ℝ) (j : ℕ) :
    |iteratedDeriv j (P a H r) x| ≤ |a| * (Real.exp (r/2) * j.factorial * C) := by
  unfold P
  rw [view_jet]
  simp only [pulse,map_smul,smul_eq_mul,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (jet_bound ..).trans
  rw [fall_eq (neg_nonneg.mpr hr),neg_neg]
  exact mul_le_mul_of_nonneg_left h.size (by positivity)

theorem V_bound (h : Estimates a C H) (hr : r≤0) (x : ℝ) (j : ℕ) :
    |iteratedDeriv j (V a H r) x| ≤ a^2 * (Real.exp (r/2) * j.factorial * C) := by
  unfold V
  rw [view_jet]
  simp only [fraction,map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (sq_nonneg a)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (jet_bound ..).trans
  rw [fall_eq (neg_nonneg.mpr hr),neg_neg]
  exact mul_le_mul_of_nonneg_left h.densitySize (by positivity)

end Estimates
end Auxiliary

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.response_time
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.response_space
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.source_value
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.early_integral
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.cubic_ratio
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.cubic_offset
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.offset_bound
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.uniform
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.terminal_analytic
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.Estimates.fifth
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.Estimates.P_bound
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.Estimates.V_bound
