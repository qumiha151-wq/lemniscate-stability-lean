import Migration.Carrier.OppositeHeat.HeatGain

/-! # Full spatial regularity of the stress on every interior interval -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace OppositeHeat

section
open Junction Modulation Reconstruction Wiener Evolution Frequency LongPeriod CellFourier
open Smoothing ChartRegularity
variable {a b c d t x D K C w r : ℝ} {j : ℕ} {n : ℤ}
variable {u v : ℝ → ℂ} {α : ℝ → ℝ} {X V F G H Y : ℝ → ℝ → ℂ}
variable {f g : ℝ → ℝ → ℝ} {Φ : Correction.Fields}
open ArcGauge

theorem time_strip {φ : ℝ → ℝ} (z : b<0) (c : OnPast (fun t _ => φ t)) :
    Continuous (fun t : Icc a b => φ t) :=
  (strip_cont z c).comp (f:=fun t => (t,0)) (by fun_prop)

variable (h : Seed Φ)
include h

theorem speed_source (z : b<0) (m : Absolute a b j (ratio Φ)) :
    RealOrder a b j (speedSource Φ) := by
  have R := RealOrder.fixed (a:=a) (j:=j) (time_strip z h.dilation_cont)
  have C := RealOrder.fixed (a:=a) (j:=j) (time_strip z h.cFactor)
  have T := RealOrder.fixed (v:=fun t => factorT Φ t / ChartRegularity.factor Φ t) (a:=a) (j:=j)
    (time_strip (φ:=fun t => factorT Φ t / ChartRegularity.factor Φ t) z (h.cFactorT.div h.cFactor (fun _ b _ => (h.factor_pos b).ne')))
  exact (((RealOrder.const 2).mul R).sub T).add
    (((RealOrder.const 2).mul (C.pow 2)).mul (m.pow 2).real)

theorem speed_order (z : b<0) (m : Absolute a b j (ratio Φ)) :
    RealOrder a b j (angularSpeed Φ) := by
  have R : RealOrder a b (j+1) (speedRest Φ) := by
    apply (speed_source h z m).integrate (strip_cont z h.speed_rest) _
      (fun _ b => h.speed_equation _ (b.2.trans_lt z))
    intro t ht x
    have b' := ht.2.trans_lt z
    simp only [speedRest,h.angular_period b' x,h.ratio_period b' x]
  have C := RealOrder.fixed (a:=a) (j:=j) (time_strip z h.cFactor)
  have E := (R.lower (Nat.le_succ j)).add (((RealOrder.const 2).mul (C.pow 2)).mul m.real)
  simpa only [speedRest,sub_add_cancel] using E

theorem flux_order (z : b<0) (m : Absolute a b j (ratio Φ)) :
    Absolute a b j (lowerFlux Φ) := by
  have A := RealOrder.fixed (a:=a) (j:=j) (time_strip z h.dilation_cont)
  have C := RealOrder.fixed (a:=a) (j:=j) (time_strip z h.cFactor)
  exact (Absolute.add A ((Absolute.pow C 2).mul (m.pow 2).conj)).add
    (Absolute.mul (speed_order h z m) m)

theorem flux_period (q : t<0) : Frequency.Cyclic (lowerFlux Φ t) := by
  intro x
  simp only [lowerFlux,h.angular_period q x,h.ratio_period q x]

end

/-! ## All angular moments on compact negative-time slabs -/

section
open Junction Modulation Reconstruction Wiener Evolution Frequency LongPeriod CellFourier
open Smoothing ChartRegularity
variable {a b c d t x D K C w r : ℝ} {j : ℕ} {n : ℤ}
variable {u v : ℝ → ℂ} {α : ℝ → ℝ} {X V F G H Y : ℝ → ℝ → ℂ}
variable {f g : ℝ → ℝ → ℝ} {Φ : Correction.Fields}
open ArcGauge

variable (h : Seed Φ)
include h

theorem one_step (p : b<0) (l : a<c) (m : c≤d) (r : d<b)
    (u : Absolute a b j (ratio Φ)) : Absolute c d (j+1) (ratio Φ) := by
  obtain ⟨D,z,w⟩ := isCompact_Icc.exists_forall_le' (s:=Icc a b)
    (f:=fun t => ChartRegularity.factor Φ t ^ 2)
    (continuousOn_iff_continuous_domRestrict.mpr ((time_strip p h.cFactor).pow 2))
    (fun _ e => sq_pos_of_pos (h.factor_pos (e.2.trans_lt p)))
  apply conjugate_gain p l m r h.ratio_first h.ratio_xx h.second_cont h.lower_x h.lowerX_cont
    (fun _ e => h.ratio_period e) (fun _ e => flux_period h e) _ z w u (flux_order h p u)
  intro t k x
  rw [Complex.ofReal_pow,h.classical k]

theorem initial (p : b<0) : Absolute a b 0 (ratio Φ) := by
  apply absolute_of_spatial _ (fun _ e => h.ratio_period (e.2.trans_lt p))
  exact slab_succ (strip_cont p h.ratio_first.cont)
    (fun t k => h.ratio_first.space _ (k.2.trans_lt p))
    (slab_succ (strip_cont p h.ratio_first.cq) (fun t k => h.ratio_xx _ (k.2.trans_lt p))
      (slab_zero (strip_cont p h.second_cont)))

theorem all_moments (l : a≤b) (p : b<0) (k : ℕ) : Absolute a b k (ratio Φ) := by
  induction k generalizing a b with
  | zero => exact initial h p
  | succ i ih =>
    exact one_step h (b:=b/2) (a:=a-1) (by linarith) (by linarith) l (by linarith)
      (ih (by linarith) (by linarith))

theorem ratio_rows (p : b<0) : Rows a b 0 (ratio Φ) :=
  start_rows fun _ _ l j => (all_moments h l p j).spatial

end

/-! ## Integrate the spatial logarithmic derivative to recover the full stress -/

section
open Junction Modulation Reconstruction Wiener Evolution Frequency LongPeriod CellFourier
open Smoothing ChartRegularity
variable {a b c d t x D K C w r : ℝ} {j : ℕ} {n : ℤ}
variable {u v : ℝ → ℂ} {α : ℝ → ℝ} {X V F G H Y : ℝ → ℝ → ℂ}
variable {f g : ℝ → ℝ → ℝ} {Φ : Correction.Fields}
open ArcGauge

open MaterialPhase.Chart

def angularStress (Φ : Correction.Fields) := pull Φ (MaterialPhase.Chart.stress Φ)

variable (h : Seed Φ)
include h

theorem field_x : DQ (angularStress Φ) (fun t x => ratio Φ t x * angularStress Φ t x) :=
  h.dx_pull h.stress_dx

theorem field_slab (l : a≤b) (p : b<0) (k : ℕ) : Slab a b k (angularStress Φ) := by
  have c : Continuous (family a b (angularStress Φ)) :=
    strip_cont p (h.pull_cont h.stress_first.cont)
  induction k with
  | zero => exact slab_zero c
  | succ i ih =>
    refine slab_succ (g:=fun t x => ratio Φ t x * angularStress Φ t x) c
      (fun _ w => field_x h _ (w.2.trans_lt p)) ?_
    exact ((all_moments h l p i).spatial.pair ih).map
      (H:=fun y => y.1*y.2) (by intros; fun_prop)

theorem field_rows (p : b<0) : Rows a b 0 (angularStress Φ) :=
  start_rows fun _ _ l j => field_slab h l p j

end

end OppositeHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.OppositeHeat.speed_source
#print axioms MigrationGeometry.Carrier.OppositeHeat.speed_order
#print axioms MigrationGeometry.Carrier.OppositeHeat.flux_order
#print axioms MigrationGeometry.Carrier.OppositeHeat.flux_period
#print axioms MigrationGeometry.Carrier.OppositeHeat.one_step
#print axioms MigrationGeometry.Carrier.OppositeHeat.initial
#print axioms MigrationGeometry.Carrier.OppositeHeat.all_moments
#print axioms MigrationGeometry.Carrier.OppositeHeat.ratio_rows
#print axioms MigrationGeometry.Carrier.OppositeHeat.field_x
#print axioms MigrationGeometry.Carrier.OppositeHeat.field_slab
#print axioms MigrationGeometry.Carrier.OppositeHeat.field_rows
