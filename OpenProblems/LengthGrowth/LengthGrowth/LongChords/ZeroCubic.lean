import LengthGrowth.LongChords.ZeroSmall

/-! # The cubic curvature test with no stress floor -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}

namespace Angular
open Oscillation.Rotor.Moments Label.Cubic
variable {B : ℝ}

open Label.Cubic.Row
variable {u₀ : Row P ε} {k₀ : Jet} {w : Test} (h₀ : Size u₀.sample K)
include h₀

theorem gauge (x) : |u₀.sample.density.drift x|≤Axis.fee K*(1+u₀.sample.diss) := by
  let v := Zero.axis u₀.lane h₀ u₀.offset
  have k := v.gauge (integrals u₀.lane h₀ u₀.offset).2
    (u₀.sample.density.code x+u₀.offset)
  have a : v.cost=u₀.sample.diss := (integrals u₀.lane h₀ u₀.offset).1
  change |u₀.sample.density.drift
    (u₀.sample.density.param u₀.offset (u₀.sample.density.code x+u₀.offset))|≤Axis.fee K*(1+v.cost) at k
  rwa [u₀.sample.density.left,a] at k

theorem estimated (e : Controlled k₀ w K B) (x) :
    |u₀.density k₀ w x|≤ε*u₀.sample.ρ x*B ∧
    |u₀.remainder k₀ w x|≤u₀.sample.ρ x*(B*(2*(u₀.sample.f x)^2+1+|u₀.sample.density.drift x|)) := by
  have i := u₀.sample.high
  have p := u₀.sample.speed x
  have j := u₀.sample.density.mp
  have a := e ε ⟨i.le,h₀.small⟩ u₀.invM
    ⟨inv_nonneg.mpr j.le,by rw [invM,←one_div];exact h₀.inverse⟩
    _ _ (h₀.height x) (h₀.momentum x) (u₀.angle x) (u₀.lane.normT x) (u₀.lane.normN x) (u₀.labelY x)
  unfold prices at a
  have g {x y z w : ℝ} (h : |x|+|y|+|z|+|w|≤B) :
      |x|≤B ∧ |y|≤B ∧ |z|≤B ∧ |w|≤B := by
    have l := abs_nonneg x
    have r := abs_nonneg y
    have m := abs_nonneg z
    have v := abs_nonneg w
    constructor
    · linarith
    exact ⟨by linarith,by linarith,by linarith⟩
  obtain ⟨m,n,r,l⟩ := g a
  constructor
  · rw [Row.density,mul_assoc (ε*u₀.sample.ρ x),mul_assoc (ε*u₀.sample.ρ x),abs_mul,
      abs_of_pos (mul_pos i p)]
    exact mul_le_mul_of_nonneg_left m (mul_pos i p).le
  · rw [remainder,abs_mul,abs_of_pos p]
    apply mul_le_mul_of_nonneg_left _ p.le
    unfold error
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_add_le _ _) _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (u₀.sample.f x))]
    have b := (abs_nonneg _).trans n
    have v : |u₀.sample.f x|≤u₀.sample.f x^2+1 :=
      by nlinarith [sq_abs (u₀.sample.f x),sq_nonneg (|u₀.sample.f x|-1)]
    linarith only [mul_le_mul_of_nonneg_right n (sq_nonneg (u₀.sample.f x)),
      mul_le_mul_of_nonneg_right r (abs_nonneg (u₀.sample.f x)),mul_le_mul_of_nonneg_left v b,
      mul_le_mul_of_nonneg_right l (abs_nonneg (u₀.sample.density.drift x))]

theorem primitive_size (m : 1≤B) (e : Controlled k₀ w K B) :
    |prim (u₀.density k₀ w) P|≤ε*B*K := by
  have cr : Continuous (u₀.density k₀ w) := by
    have f := u₀.sample.cr
    have h := u₀.sample.cu
    have c := k₀.ch.comp u₀.angle_ct
    have d := w.cv.comp u₀.coord_ct
    simp only [Function.comp_def] at c d
    unfold Row.density
    fun_prop
  have i := u₀.sample.period.le
  have cp : Continuous (fun x => ε*u₀.sample.ρ x*B) :=
    (continuous_const.mul u₀.sample.cr).mul continuous_const
  apply (intervalIntegral.abs_integral_le_integral_abs i).trans
  apply (intervalIntegral.integral_mono_on i (cr.abs.intervalIntegrable _ _)
    (cp.intervalIntegrable _ _) (fun x _ => (estimated h₀ e x).1)).trans
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,mul_right_comm]
  have p := u₀.sample.high
  exact mul_le_mul_of_nonneg_left h₀.len (by positivity)

theorem residual_size (m : 1≤B) (e : Controlled k₀ w K B) :
    |prim (u₀.remainder k₀ w) P|≤B*(2+K*(1+Axis.fee K))*(1+u₀.sample.diss) := by
  let d := u₀.sample.diss
  have a := u₀.sample.cr
  have b := u₀.sample.df.continuous
  have k := h₀.large
  have v : Continuous (fun x => u₀.sample.ρ x*u₀.sample.f x^2) := a.mul (b.pow 2)
  have r : 0≤d := intervalIntegral.integral_nonneg u₀.sample.period.le
    (fun t _ => mul_nonneg (u₀.sample.speed t).le (sq_nonneg _))
  let C := Axis.fee K
  have pC : 0≤C := by unfold C Axis.fee;positivity
  let L := 1+C*(d+1)
  have j : Continuous (fun x => 2*(u₀.sample.ρ x*u₀.sample.f x^2)) := continuous_const.mul v
  have y : Continuous (fun x => u₀.sample.ρ x*L) := a.mul continuous_const
  have p : Continuous (fun x => B*(2*(u₀.sample.ρ x*u₀.sample.f x^2)+u₀.sample.ρ x*L)) :=
    continuous_const.mul (j.add y)
  have i := u₀.sample.period.le
  apply (intervalIntegral.abs_integral_le_integral_abs i).trans
  apply (intervalIntegral.integral_mono_on i
    ((u₀.continuous k₀ w).2.2.abs.intervalIntegrable _ _) (p.intervalIntegrable _ _) _).trans
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (j.intervalIntegrable _ _)
      (y.intervalIntegrable _ _),intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const]
    change B*(2*d+u₀.sample.len*L)≤B*(2+K*(1+C))*(1+d)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have v₀ : 0≤L := by unfold L;positivity
    have u := mul_le_mul_of_nonneg_right h₀.len v₀
    unfold L at u ⊢
    nlinarith only [u,mul_nonneg (zero_le_one.trans k) r]
  · intro t _
    apply (estimated h₀ e t).2.trans
    have s := u₀.sample.speed t
    rw [show B*(2*(u₀.sample.ρ t*u₀.sample.f t^2)+u₀.sample.ρ t*L)=
      u₀.sample.ρ t*(B*(2*u₀.sample.f t^2+L)) by ring]
    apply mul_le_mul_of_nonneg_left _ s.le
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have o := gauge h₀ t
    unfold L d C
    linarith only [o]

end Angular

end

/-! ## Cubic cancellation on the physical and normalized clocks -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}

namespace Angular
open Oscillation.Rotor.Moments Label.Cubic
variable {B : ℝ}

variable {p₀ : Flow T K M} (a₁ : SmoothStart p₀) (l₀ : Projection) (k₀ : Jet) (w : Test)
variable (j₁ : Adequate p₀ c) (h₁ : scale K≤1)
  (bb₁ : 1≤B) (ctr₁ : Controlled k₀ w (limitSize c M) B)
section
include j₁ h₁ bb₁ ctr₁
theorem correction_bound (i : t∈Icc 0 T) :
    |prim (correction a₁ l₀ k₀ w) t|≤factor (limitSize c M) B (Axis.fee (limitSize c M))*(T+M^2) := by
  let H := factor (limitSize c M) B (Axis.fee (limitSize c M))
  have v : 1≤limitSize c M := (j₁.bounds h₁ i).large
  have r : 0≤H := by unfold H factor Axis.fee;positivity
  have y := (rates a₁ l₀ k₀ w).2
  have u : IntervalIntegrable p₀.loss volume 0 t :=
    (p₀.cl.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc i.1
  have g : IntervalIntegrable (fun s => H*(1+p₀.loss s)) volume 0 t :=
    (intervalIntegrable_const.add u).const_mul _
  apply (intervalIntegral.abs_integral_le_integral_abs i.1).trans
  apply (intervalIntegral.integral_mono_on i.1 (y.abs.intervalIntegrable _ _) g _).trans
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const u,intervalIntegral.integral_const,
      sub_zero,smul_eq_mul,mul_one]
    apply mul_le_mul_of_nonneg_left _ r
    linarith only [i.2,p₀.total i,p₀.positive t,p₀.bounded (left_mem_Icc.mpr p₀.duration.le)]
  · intro s m
    have a := j₁.bounds h₁ (show s∈Icc 0 T from ⟨m.1,m.2.trans i.2⟩)
    have z := residual_size (u₀:=row a₁ l₀ s) a bb₁ ctr₁
    change |correction a₁ l₀ k₀ w s|≤H*(1+(dataAt p₀ s).diss) at z
    rwa [Geometry.cost _ m.1] at z

def allow (T M c B : ℝ) :=
  2*B*limitSize c M+factor (limitSize c M) B (Axis.fee (limitSize c M))*(T+M^2)

theorem cost_bound (i : t∈Icc 0 T) :
    |prim (integral a₁ l₀ k₀ w) t|≤scale K*allow T M c B := by
  have h (r : ℝ) (m : r∈Icc 0 T) :
      |cubic a₁ l₀ k₀ w r|≤scale K*B*limitSize c M :=
    primitive_size (u₀:=row a₁ l₀ r) (j₁.bounds h₁ m) bb₁ ctr₁
  have f := correction_bound a₁ l₀ k₀ w j₁ h₁ bb₁ ctr₁ i
  have s : 0≤scale K := by unfold scale;positivity
  rw [primitive a₁ l₀ k₀ w i.1]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  rw [abs_mul,abs_of_nonneg s]
  unfold allow
  linarith only [h t i,h 0 (left_mem_Icc.mpr p₀.duration.le),mul_le_mul_of_nonneg_left f s]

end
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} (u₁ : Cohort ps c)
def signal (n : ℕ) (s : ℝ) :=
  (ps n).alpha s*integral (u₁.smooth n) l₀ k₀ w ((ps n).phys s)

theorem cancel : TendstoUniformlyOn (fun n => prim (signal l₀ k₀ w u₁ n)) (fun _ => 0)
    atTop (Icc 0 1) := by
  obtain ⟨B,b,d⟩ := control k₀ w (limitSize c M)
  have e : Tendsto (fun n => scale (k₁ n)*allow T M c B) atTop (𝓝 0) := by
    simpa only [zero_mul] using u₁.little.mul_const (allow T M c B)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε i
  filter_upwards [e.eventually (gt_mem_nhds i)] with n j
  intro x h
  rw [Real.dist_eq,zero_sub,abs_neg]
  change |prim (fun x => (ps n).alpha x*integral (u₁.smooth n) l₀ k₀ w ((ps n).phys x)) x|<ε
  rw [
    Label.Cubic.clock_primitive (ps n) (rates (u₁.smooth n) l₀ k₀ w).1 h]
  exact lt_of_le_of_lt (cost_bound (u₁.smooth n) l₀ k₀ w (u₁.base n)
    (u₁.small n) b d ((ps n).within h)) j

end Angular

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.gauge
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.residual_size
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.correction_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Angular.cancel
