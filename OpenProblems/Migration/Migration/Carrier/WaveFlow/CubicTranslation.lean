import Migration.Carrier.WaveFlow.PeriodicGraph
import Migration.Drift.Spectrum

/-! # From the signed space-time integral to the cubic translation of the graph -/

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
open Drift

def mean (u : Waves) (t : ℝ) := avg (2*π) (fun x => view t x u)

theorem cycle_pos : 0 < 2*π := by positivity

theorem mean_bound (u : Waves) (t : ℝ) : |mean u t| ≤ fall t * ‖u‖ :=
  avg_bound cycle_pos (fun x => view_bound t x u)

theorem mean_cont (u : Waves) : Continuous (mean u) :=
  continuous_avg (f:=fun t x => view t x u) (joint_jet 0 u) _

theorem mean_limit (u : Waves) : Tendsto (mean u) atTop (𝓝 0) := by
  apply squeeze_zero_norm (fun t => (Real.norm_eq_abs _).le.trans (mean_bound u t))
  simpa using fall_limit.mul_const ‖u‖

theorem mean_int (u : Waves) : IntegrableOn (mean u) (Ioi (0:ℝ)) := by
  apply ((integrableOn_exp_mul_Ioi (by norm_num : -(1/2:ℝ)<0) 0).mul_const ‖u‖).mono'
    (mean_cont u).aestronglyMeasurable
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro t ht
  rw [Real.norm_eq_abs,show -(1/2:ℝ)*t = -t/2 by ring,←fall_eq (le_of_lt ht)]
  exact mean_bound u t

theorem jet_cycle (j : ℕ) (u : Waves) (t : ℝ) :
    jet j t (2*π) u = jet j t 0 u := by
  simpa only [zero_add] using jet_period j u t 0

theorem mean_jet_zero (hj : 0<j) (u : Waves) (t : ℝ) :
    avg (2*π) (fun x => jet j t x u) = 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  apply Eq.trans _ (avg_const cycle_pos 0)
  apply avg_flux (flux:=fun y => jet i t y u) (slice_jet ..) continuous_const _
    (jet_cycle ..)
  intro x
  rw [sub_zero]
  exact jet_deriv ..

namespace Law

theorem mean_time (L : Law) (u : Waves) (ht : 0<t) :
    HasDerivAt (mean (L.run u)) (mean u t) t := by
  let g := fun t x => view t x u - L.sign * jet L.order t x (L.run u)
  apply (avg_deriv (f:=fun t x => view t x (L.run u)) (df:=g) cycle_pos ht
    (joint_jet 0 (L.run u)) ((joint_jet 0 u).sub (continuous_const.mul (joint_jet L.order _)))
    (fun a ha x => by simpa only [zero_add,view,g] using L.equation 0 u x ha)).congr_deriv
  have h : 0<L.order := by cases L <;> decide
  obtain ⟨i,d⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  apply avg_flux (flux:=fun y => -L.sign * jet i t y (L.run u))
    ((slice_jet ..).sub (continuous_const.mul (slice_jet ..))) (slice_jet ..)
  · intro x
    simp only [Pi.sub_apply,Pi.mul_apply]
    rw [d]
    apply ((jet_deriv i t x (L.run u)).const_mul (-L.sign)).congr_deriv
    ring
  rw [jet_cycle]

theorem translation {L : Law} (h : L ≠ .reverse) (u : Waves) :
    -view 0 0 (L.run u) = Drift.mass (mean u) := by
  have d := integral_Ioi_of_hasDerivAt_of_tendsto
    (mean_cont (L.run u)).continuousWithinAt (f':=mean u) (a:=(0:ℝ))
    (fun _ ht => L.mean_time u ht) (mean_int u) (mean_limit (L.run u))
  have e : mean (L.run u) 0 = view 0 0 (L.run u) := by
    unfold mean
    rw [show (fun x => view 0 x (L.run u)) = fun _ => view 0 0 (L.run u)
      from funext (initial h u),avg_const cycle_pos]
  rw [zero_sub,e] at d
  rw [Drift.mass,d]

end Law

end

/-! ## Identification with the two-frequency profile in the drift law -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
open Drift

abbrev pair := Drift.Profile.pair 1 (by decide) 1 (-1) 0 0
abbrev late := Law.beam.seed (by decide) 0
abbrev early := Law.heat.seed (by decide) 0

theorem harmonic_two {L : Law} (h : L ≠ .reverse) (k : n≠0) (x : ℝ) (ht : 0≤t) :
    jet 2 t x (L.harmonic h n k 0) =
      (-(n:ℝ)^2 * Real.exp (-L.freq n*t))*Real.cos (n*x) := by
  rw [jet_eq,L.harmonic_read h n k 0 2 x ht,add_zero,ξ,mul_pow,Complex.I_sq]
  rw [←Complex.ofReal_intCast,←Complex.ofReal_pow,←Complex.ofReal_one,
    ←Complex.ofReal_neg,←Complex.ofReal_mul,←Complex.ofReal_mul,Complex.re_ofReal_mul,
    tone,Complex.exp_ofReal_mul_I_re]
  ring

theorem late_two (x : ℝ) (ht : 0≤t) :
    jet 2 t x late = Profile.exampleCell.u 0 t x := by
  change jet 2 t x late = Profile.u pair 0 t x
  rw [late,Law.seed,map_sub,harmonic_two _ _ _ ht,harmonic_two _ _ _ ht]
  norm_num [show Law.beam ≠ Law.reverse by decide,Profile.u,Fintype.sum_bool,pair,Profile.pair,Drift.Mode.u,Drift.Mode.w,
    Drift.Mode.amp,Drift.Mode.angle,Law.freq,Law.order]

theorem early_one (x : ℝ) (ht : 0≤t) :
    jet 1 t x early = Profile.exampleCell.z t x := by
  have e : (fun y => jet 0 t y early) = Profile.graph pair t 0 := by
    funext y
    rw [early,← show view t y _ = jet 0 t y (Law.heat.seed (by decide) 0) from rfl,
      Law.seed_value _ _ _ ht]
    norm_num [show Law.heat ≠ Law.reverse by decide,Profile.graph,Fintype.sum_bool,pair,Profile.pair,Drift.Mode.graph,Drift.Mode.w,
      Drift.Mode.amp,Drift.Mode.angle,Law.freq,Law.order]
    ring
  have d := jet_deriv 0 t x early
  rw [e] at d
  exact d.unique (Profile.graph_x pair t x)

theorem early_two (x : ℝ) (ht : 0≤t) :
    jet 2 t x early = Profile.exampleCell.u t 0 x := by
  have d := jet_deriv 1 t x early
  rw [show (fun y => jet 1 t y early) = Profile.exampleCell.z t from
    funext fun y => early_one y ht] at d
  exact d.unique ((Profile.exampleCell.slice t ht).dz x)

theorem early_three (x : ℝ) (ht : 0≤t) :
    jet 3 t x early = Profile.exampleCell.ux t 0 x := by
  have d := jet_deriv 2 t x early
  rw [show (fun y => jet 2 t y early) = Profile.exampleCell.u t 0 from
    funext fun y => early_two y ht] at d
  exact d.unique ((Profile.exampleCell.spatial t 0 ht le_rfl).d0 x)

theorem late_cube (t : ℝ) : Profile.exampleCell.J 0 t = 3 * Real.exp (-18*t) := by
  unfold Profile.exampleCell
  rw [Profile.J_formula]
  norm_num [Fintype.sum_prod_type,Fintype.sum_bool,Profile.pair,Drift.Mode.piece,
    Drift.Mode.coeff,Drift.Mode.resonance,Drift.Mode.matchPhase,Drift.Mode.w,Drift.Mode.speed]
  ring

end

/-! ## The cubic mean of the actual graph forcing -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
open Drift
namespace Graph

theorem cubic_source (x : ℝ) (ht : 0≤t) :
    view t x (source 0 0) =
      2*(jet 1 t x late)^2*jet 4 t x late +
      10*jet 1 t x late*jet 2 t x late*jet 3 t x late +
      5/2*(jet 2 t x late)^3 := by
  simp only [source,poly_value,shape,Law.view_shape _ _ _ _ _ _ ht]
  simp only [Law.profile,zero_smul,add_zero,RHS,late]
  ring

theorem cubic_average (ht : 0≤t) :
    mean (source 0 0) t = -(1/2) * Profile.exampleCell.J 0 t := by
  let F := fun x => 2*(jet 1 t x late)^2 * jet 3 t x late +
    3 * jet 1 t x late * (jet 2 t x late)^2
  change mean (source 0 0) t = -(1/2) * avg (2*π)
    (fun x => (Profile.exampleCell.u 0 t x)^3)
  rw [←avg_smul,show (fun x => -(1/2:ℝ)*(Profile.exampleCell.u 0 t x)^3) =
      fun x => -(1/2:ℝ)*(jet 2 t x late)^3 by
        funext x; rw [late_two x ht]]
  apply avg_flux (flux:=F) (slice_jet 0 _ _) (continuous_const.mul ((slice_jet 2 late t).pow 3))
  · intro x
    have p := jet_deriv 1 t x late
    have q := jet_deriv 2 t x late
    have r := jet_deriv 3 t x late
    apply ((((p.pow 2).const_mul 2).mul r).add ((p.const_mul 3).mul (q.pow 2))).congr_deriv
    rw [←show view t x _ = jet 0 t x (source 0 0) from rfl,cubic_source x ht]
    norm_num
    ring
  unfold F
  rw [jet_cycle,jet_cycle,jet_cycle]

theorem cubic_rate (ht : 0≤t) :
    mean (source 0 0) t = -(3/2) * Real.exp (-18*t) := by
  rw [cubic_average ht,late_cube]
  ring

theorem cubic_shift : shift (source 0 0) = -1/12 := by
  apply Eq.trans _ Profile.example_drift.2.1
  rw [shift,Law.translation (L:=.beam) (by decide),Drift.Cell.Q₃,←Drift.mass_smul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => cubic_average (le_of_lt ht)

theorem shift_bound (u : Waves) : |shift u| ≤ 2 * ‖u‖ := by
  rw [shift,abs_neg]
  apply (view_bound ..).trans
  exact (mul_le_of_le_one_left (norm_nonneg _) (fall_le _)).trans
    (Law.beam.lift_bound (Nat.zero_le _) _)

theorem shift_error (u v : Waves) : |shift u - shift v| ≤ 2 * ‖u - v‖ := by
  convert shift_bound (u-v) using 2
  simp only [shift,map_sub]
  ring

theorem mean_error (u v : Waves) (t : ℝ) :
    |mean u t - mean v t| ≤ fall t * ‖u-v‖ := by
  have e : mean (u-v) t = mean u t - mean v t := by
    simp only [mean,Drift.avg,view,map_sub,intervalIntegral.integral_sub
      ((slice_jet 0 u t).intervalIntegrable ..) ((slice_jet 0 v t).intervalIntegrable ..),mul_sub]
  rw [←e]
  exact mean_bound ..

end Graph

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Law.translation
#print axioms MigrationGeometry.Carrier.WaveFlow.Law.mean_time
#print axioms MigrationGeometry.Carrier.WaveFlow.mean_jet_zero
#print axioms MigrationGeometry.Carrier.WaveFlow.late_two
#print axioms MigrationGeometry.Carrier.WaveFlow.early_two
#print axioms MigrationGeometry.Carrier.WaveFlow.early_three
#print axioms MigrationGeometry.Carrier.WaveFlow.late_cube
#print axioms MigrationGeometry.Carrier.WaveFlow.Graph.cubic_shift
#print axioms MigrationGeometry.Carrier.WaveFlow.Graph.cubic_rate
