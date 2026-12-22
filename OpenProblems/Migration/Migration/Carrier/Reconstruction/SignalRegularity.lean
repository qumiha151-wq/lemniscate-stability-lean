import Migration.Carrier.CellFourier.PointwiseInverse

/-! # Space and time differentiation of an actual long-period series -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Reconstruction

section

open Frequency Evolution LongPeriod CellFourier
variable {N : ℤ} {a b t : ℝ} {j k r : ℕ} {p q : ℤ → Paths a b}
  (l : a ≤ b) (x : ℝ)

def packet (N : ℤ) (p : ℤ → Paths a b) (x : ℝ) :=
  ∑' m, tone (waveNo N m) x • p m

theorem absolute (s : OrderSum (weight N) j p) : Summable (fun m => ‖p m‖) := by
  simpa only [OrderSum,pow_zero,one_mul] using (order_lower (weight_one N) (Nat.zero_le _) s).1

theorem packet_sum (s : OrderSum (weight N) j p) :
    HasSum (fun m => tone (waveNo N m) x • p m) (packet N p x) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded (absolute s)
  intro n
  rw [norm_smul,tone_norm,one_mul]

theorem packet_eval (s : OrderSum (weight N) j p) (τ : Icc a b) :
    packet N p x τ = value N p τ x := by
  symm
  apply HasSum.tsum_eq
  apply ((ContinuousMap.evalCLM ℂ τ).hasSum (packet_sum x s)).congr_fun
  intro i
  exact mul_comm ..

theorem packet_evolves (s : OrderSum (weight N) j p) (v : OrderSum (weight N) k q)
    (h : ∀ m, Evolves (p m) (incl a b (q m))) :
    Evolves (packet N p x) (incl a b (packet N q x)) := by
  apply evolves_sum (fun m => (h m).smul (tone (waveNo N m) x)) (packet_sum x s)
  exact ((incl a b).hasSum (packet_sum x v)).congr_fun (fun _ => (map_smul ..).symm)

theorem time_deriv {y z : Paths a b} (h : Evolves y (incl a b z)) (s : t ∈ Ioo a b) :
    HasDerivAt (liftPath l y) (liftPath l z t) t := by
  have c := liftPath_cont l z
  have d := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable a t)
    (c.stronglyMeasurableAtFilter ..) c.continuousAt
  apply (d.add_const (liftPath l y a)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds s.1 s.2] with u hu
  let w : Icc a b := ⟨u,Ioo_subset_Icc_self hu⟩
  let o : Icc a b := ⟨a,left_mem_Icc.mpr l⟩
  have r := h w o
  rw [cumulative_incl (fun t => (liftPath_eq l _ t).symm),
    cumulative_incl (fun t => (liftPath_eq l _ t).symm)] at r
  change liftPath l y w = (∫ s in a..(w:ℝ), liftPath l z s) + liftPath l y o
  rw [liftPath_eq,liftPath_eq]
  simpa only [o,intervalIntegral.integral_same,sub_zero] using sub_eq_iff_eq_add.mp r

end

/-! ## Joint continuity, periodicity, and derivatives without extending the time derivative past the endpoints -/

section

open Frequency Evolution LongPeriod CellFourier
variable {N : ℤ} {a b t : ℝ} {j k r : ℕ} {p q : ℤ → Paths a b}
  (l : a ≤ b) (x : ℝ)

def signal (N : ℤ) (l : a ≤ b) (p : ℤ → Paths a b) (t x : ℝ) :=
  value N p (projIcc a b l t) x

theorem signal_eq (l : a ≤ b) (N : ℤ) (p : ℤ → Paths a b) (τ : Icc a b) (x : ℝ) :
    signal N l p τ x = value N p τ x := by
  rw [signal,projIcc_of_mem _ τ.property]

theorem signal_sum (s : OrderSum (weight N) j p) (t x : ℝ) :
    HasSum (fun m => liftPath l (p m) t * tone (waveNo N m) x) (signal N l p t x) :=
  value_sum _ x s

theorem signal_joint (s : OrderSum (weight N) j p) :
    Continuous (Function.uncurry (signal N l p)) := by
  have u : Function.uncurry (signal N l p) = fun z : ℝ × ℝ =>
      ∑' m, liftPath l (p m) z.1 * tone (waveNo N m) z.2 := rfl
  rw [u]
  refine continuous_tsum ?_ (absolute s) ?_
  · intro i
    exact ((liftPath_cont l _).comp continuous_fst).mul
      ((continuous_iff_continuousAt.mpr (fun t => (tone_deriv _ t).continuousAt)).comp continuous_snd)
  intro i z
  rw [norm_mul,tone_norm,mul_one]
  exact liftPath_le ..

theorem signal_cycle (n : 0 < N) (p : ℤ → Paths a b) (t : ℝ) :
    Function.Periodic (signal N l p t) ((N:ℝ)*(2*π)) := by
  intro x
  unfold signal value
  apply tsum_congr
  intro m
  rw [tone_shift,show tone (waveNo N m) ((N:ℝ)*(2*π)) = (1:ℂ) by
    rw [tone_scaled,inv_mul_cancel_left₀ (by positivity : (N:ℝ) ≠ 0),
      Frequency.mode,add_zero,tone_cycle],mul_one]

theorem signal_time (s : OrderSum (weight N) j p) (v : OrderSum (weight N) k q)
    (h : ∀ m, Evolves (p m) (incl a b (q m))) (b₀ : t ∈ Ioo a b) :
    HasDerivAt (fun t => signal N l p t x) (signal N l q t x) t := by
  have w {j : ℕ} {p : ℤ → Paths a b} (z : OrderSum (weight N) j p) :
      (fun t => signal N l p t x) = liftPath l (packet N p x) :=
    funext fun _ => (packet_eval x z _).symm
  rw [w s,show signal N l q t x = _ from congrFun (w v) t]
  exact time_deriv l (packet_evolves x s v h) b₀

end

/-! ## Space and mixed derivatives of long-period paths in physical coordinates -/

section

open Frequency Evolution LongPeriod CellFourier
variable {N : ℤ} {a b t : ℝ} {j k r : ℕ} {p q : ℤ → Paths a b}
  (l : a ≤ b) (x : ℝ)

theorem expand_lift (N : ℤ) (r : ℕ) (p : ℤ → Paths a b) (t : ℝ) (i : ℤ) :
    liftPath l (scalarTerm N r p i) t = TwoModes.symbolN N i ^ r * liftPath l (p i) t := rfl

theorem signal_space (s : OrderSum (weight N) j (scalarTerm N r p))
    (u : OrderSum (weight N) k (scalarTerm N (r+1) p)) (t : ℝ) :
    HasDerivAt (signal N l (scalarTerm N r p) t)
      (signal N l (scalarTerm N (r+1) p) t x) x := by
  have c (i : ℤ) : Continuous (tone (waveNo N i)) :=
    continuous_iff_continuousAt.mpr fun y => (tone_deriv _ y).continuousAt
  refine series_derivative
    (F:=fun i y => liftPath l (scalarTerm N r p i) t * tone (waveNo N i) y)
    (G:=fun i y => liftPath l (scalarTerm N (r+1) p i) t * tone (waveNo N i) y)
    (signal_sum l s t) (signal_sum l u t) ?_ (fun i => continuous_const.mul (c i))
    ?_ (absolute u) x
  · intro i y
    apply ((tone_deriv (waveNo N i) y).const_mul _).congr_deriv
    rw [expand_lift,expand_lift,TwoModes.symbolN,pow_succ]
    ring
  intro i y
  rw [norm_mul,tone_norm,mul_one]
  exact liftPath_le ..

theorem holds_derivative (h : ∀ i, Evolves (p i) (incl a b (q i))) (N : ℤ) (r : ℕ) (m : ℤ) :
    Evolves (scalarTerm N r p m) (incl a b (scalarTerm N r q m)) := by
  rw [scalarTerm,scalarTerm,map_smul]
  exact (h m).smul _

theorem mixed_time (s : OrderSum (weight N) j (scalarTerm N r p))
    (u : OrderSum (weight N) k (scalarTerm N r q))
    (h : ∀ m, Evolves (p m) (incl a b (q m))) (b₀ : t ∈ Ioo a b) :
    HasDerivAt (fun t => signal N l (scalarTerm N r p) t x)
      (signal N l (scalarTerm N r q) t x) t :=
  signal_time l x s u (holds_derivative h N r) b₀

end

end Reconstruction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Reconstruction.packet_evolves
#print axioms MigrationGeometry.Carrier.Reconstruction.time_deriv
#print axioms MigrationGeometry.Carrier.Reconstruction.signal_joint
#print axioms MigrationGeometry.Carrier.Reconstruction.signal_cycle
#print axioms MigrationGeometry.Carrier.Reconstruction.signal_time
#print axioms MigrationGeometry.Carrier.Reconstruction.signal_space
#print axioms MigrationGeometry.Carrier.Reconstruction.mixed_time
