import Migration.Carrier.Smoothing.JointRegularity
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Smooth periodic label flow and its exact Jacobian -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace NormalFlow

section
open Metric
open scoped NNReal

/-- Bounds on finite strips suffice for the characteristic equation. The
Picard chart argument is adapted from ActualFlow/OdeTrace and kept here
so that the migration project builds independently. -/
structure StripBounds (V : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous (Function.uncurry V)
  bound : ∀ T : ℝ, 0 < T → ∃ L K : ℝ≥0, ∀ t ∈ Icc (-T) T,
    (∀ x, ‖V t x‖ ≤ L) ∧ LipschitzWith K (V t)

structure PathsOf (V Z : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous (Function.uncurry Z)
  start : ∀ x : ℝ, Z 0 x = x
  rate : ∀ t x : ℝ, HasDerivAt (fun s => Z s x) (V t (Z t x)) t

variable {V Z : ℝ → ℝ → ℝ}

private theorem StripBounds.chart (h : StripBounds V) (T : ℝ) (hT : 0 < T) :
    ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (Icc (-T) T ×ˢ Icc (-T) T) ∧
      ∀ x ∈ Ioo (-T) T, F (0,x) = x ∧ ∀ t ∈ Ioo (-T) T,
        HasDerivAt (fun s => F (s,x)) (V t (F (t,x))) t := by
  obtain ⟨L,K,hb⟩ := h.bound T hT
  let r : ℝ≥0 := ⟨T,hT.le⟩
  let t₀ : Icc (-T) T := ⟨0,neg_nonpos.mpr hT.le,hT.le⟩
  have hp : IsPicardLindelof V t₀ 0 (r+L*r) r L K := by
    refine ⟨fun t ht => (hb t ht).2.lipschitzOnWith,?_,fun t ht x _ => (hb t ht).1 x,?_⟩
    · intro x _
      exact (h.cont.comp (continuous_id'.prodMk (continuous_const (y := x)))).continuousOn
    · change (L:ℝ) * max (T - 0) (0 - -T) ≤ T + (L:ℝ) * T - T
      rw [sub_zero,sub_neg_eq_add,zero_add,max_self]
      linarith
  obtain ⟨G,hg,hc⟩ := hp.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hx {x : ℝ} (h : x ∈ Icc (-T) T) : x ∈ closedBall (0:ℝ) (r:ℝ) := by
    rw [mem_closedBall,Real.dist_eq,sub_zero,abs_le]
    exact h
  refine ⟨fun p => G (p.2,p.1),hc.comp (continuous_snd.prodMk continuous_fst).continuousOn
    (fun _ h => ⟨hx h.2,h.1⟩),?_⟩
  intro x hm
  obtain ⟨he,hd⟩ := hg x (hx (Ioo_subset_Icc_self hm))
  exact ⟨he,fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

private theorem StripBounds.agree (h : StripBounds V) {T : ℝ} (hT : 0 < T)
    {f g : ℝ → ℝ}
    (hf : ∀ t ∈ Ioo (-T) T, HasDerivAt f (V t (f t)) t)
    (hg : ∀ t ∈ Ioo (-T) T, HasDerivAt g (V t (g t)) t) (he : f 0 = g 0) :
    EqOn f g (Ioo (-T) T) := by
  obtain ⟨_,K,hb⟩ := h.bound T hT
  exact ODE_solution_unique_of_mem_Ioo (v := V) (s := fun _ => univ) (K := K)
    (fun t ht => (hb t (Ioo_subset_Icc_self ht)).2.lipschitzOnWith)
    ⟨neg_neg_of_pos hT,hT⟩ (fun t ht => ⟨hf t ht,trivial⟩)
    (fun t ht => ⟨hg t ht,trivial⟩) he

theorem StripBounds.unique (h : StripBounds V) {f g : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (V t (f t)) t) (hg : ∀ t, HasDerivAt g (V t (g t)) t)
    (he : f 0 = g 0) : f = g := by
  funext t
  have ht : t ∈ Ioo (-(|t|+1)) (|t|+1) :=
    abs_lt.mp (lt_add_one _)
  exact h.agree (by positivity : 0 < |t|+1) (f := f) (g := g)
    (fun t _ => hf t) (fun t _ => hg t) he ht

theorem StripBounds.solve (h : StripBounds V) : ∃ Z : ℝ → ℝ → ℝ, PathsOf V Z := by
  choose F hc hf using h.chart
  let r (t x : ℝ) := |t|+|x|+1
  have hr (t x : ℝ) : 0 < r t x := by unfold r; positivity
  let Z (t x : ℝ) := F (r t x) (hr t x) (t,x)
  have he (T : ℝ) (hT : 0 < T) {t x : ℝ} (ht : t ∈ Ioo (-T) T) (hx : x ∈ Ioo (-T) T) :
      Z t x = F T hT (t,x) := by
    have hu : x ∈ Ioo (-(r t x)) (r t x) := abs_lt.mp (by unfold r; linarith [abs_nonneg t])
    have hv : t ∈ Ioo (-(r t x)) (r t x) := abs_lt.mp (by unfold r; linarith [abs_nonneg x])
    have h₁ := hf _ (hr t x) x hu
    have h₂ := hf _ hT x hx
    have hm := lt_min (hr t x) hT
    have hsub₁ := Ioo_subset_Ioo (neg_le_neg (min_le_left (r t x) T)) (min_le_left (r t x) T)
    have hsub₂ := Ioo_subset_Ioo (neg_le_neg (min_le_right (r t x) T)) (min_le_right (r t x) T)
    exact h.agree hm (f := fun u => F _ (hr t x) (u,x)) (g := fun u => F _ hT (u,x))
      (fun u hy => h₁.2 u (hsub₁ hy)) (fun u hy => h₂.2 u (hsub₂ hy)) (h₁.1.trans h₂.1.symm)
      (abs_lt.mp (lt_min (abs_lt.mpr hv) (abs_lt.mpr ht)))
  have ht (t x : ℝ) : t ∈ Ioo (-(r t x)) (r t x) :=
    abs_lt.mp (by unfold r; linarith [abs_nonneg x])
  have hx (t x : ℝ) : x ∈ Ioo (-(r t x)) (r t x) :=
    abs_lt.mp (by unfold r; linarith [abs_nonneg t])
  refine ⟨Z,?_,fun x => (hf _ (hr 0 x) x (hx 0 x)).1,?_⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨t,x⟩
    have np := Ioo_mem_nhds (ht t x).1 (ht t x).2
    have nq := Ioo_mem_nhds (hx t x).1 (hx t x).2
    refine ((hc _ (hr t x)).continuousAt
      (prod_mem_nhds (mem_of_superset np Ioo_subset_Icc_self)
        (mem_of_superset nq Ioo_subset_Icc_self))).congr ?_
    filter_upwards [prod_mem_nhds np nq] with p hp
    exact (he _ (hr t x) hp.1 hp.2).symm
  · intro t x
    refine ((hf _ (hr t x) x (hx t x)).2 t (ht t x)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (ht t x)] with u hu
    exact he _ (hr t x) hu (hx t x)

theorem PathsOf.shift (h : PathsOf V Z) (hv : StripBounds V) {p : ℝ}
    (hp : ∀ t, Function.Periodic (V t) p) (t x : ℝ) : Z t (x+p) = Z t x + p := by
  have he := hv.unique (f := fun s => Z s (x+p)) (g := fun s => Z s x+p)
    (fun s => h.rate s (x+p)) (fun s => by
      rw [hp s (Z s x)]
      exact (h.rate s x).add_const p) (by simp only [h.start])
  exact congrFun he t

end

/-! ## The positive Jacobian from an exact difference formula -/

section
open Smoothing ArcGauge Evolution
variable {a b c t s x y r m κ : ℝ} {X V Y : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {u v w q : ℝ → ℝ → ℝ} {j i : ℕ}

def pathSlope (v q : ℝ → ℝ → ℝ) (x y t : ℝ) :=
  sampleSlope v (q t x) t (q t y)

def jacobian (v q : ℝ → ℝ → ℝ) (t x : ℝ) :=
  Real.exp (∫ s in (0:ℝ)..t, v s (q s x))

theorem slope_path (k : Continuous (Function.uncurry v))
    (h : PathsOf u q) (x : ℝ) :
    Continuous (Function.uncurry (pathSlope v q x)) := by
  have a₀ : Continuous (fun z : (ℝ × ℝ) × ℝ => q z.1.2 x) :=
    h.cont.comp (continuous_fst.snd.prodMk continuous_const)
  have a₁ : Continuous (fun z : (ℝ × ℝ) × ℝ => q z.1.2 z.1.1) :=
    h.cont.comp (continuous_fst.snd.prodMk continuous_fst.fst)
  exact fixed_continuous
    (F:=fun z : (ℝ × ℝ) × ℝ =>
      v z.1.2 ((q z.1.2 z.1.1-q z.1.2 x)*z.2+q z.1.2 x))
    (k.comp (continuous_fst.snd.prodMk (((a₁.sub a₀).mul continuous_snd).add a₀))) zero_le_one

variable (h : PathsOf u q) (k : Continuous (Function.uncurry v))
  (d : ∀ t x, HasDerivAt (u t) (v t x) x)
include h k d

theorem PathsOf.increment (x y t : ℝ) :
    q t y - q t x = (y-x) * Real.exp (∫ s in (0:ℝ)..t, pathSlope v q x y s) := by
  let A := pathSlope v q x y
  let I (t : ℝ) := ∫ s in (0:ℝ)..t, A s
  let P (t : ℝ) := (q t y - q t x) * Real.exp (-I t)
  have c : Continuous A := (slope_path k h x).uncurry_left y
  have e (s : ℝ) : u s (q s y) - u s (q s x) = (q s y-q s x)*A s :=
    sample_exact (U:=u) (on_slab k) (fun r _ => d r)
      (left_mem_Icc.mpr (le_refl s)) _ _
  have a₀ (r : ℝ) : HasDerivAt P 0 r := by
    have j : HasDerivAt I (A r) r := (c.integral_hasStrictDerivAt 0 r).hasDerivAt
    apply (((h.rate r y).sub (h.rate r x)).mul j.neg.exp).congr_deriv
    rw [e]
    simp only [Pi.sub_apply]
    ring
  have m := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=t)
    (fun r _ => a₀ r) intervalIntegrable_const
  rw [intervalIntegral.integral_zero,eq_comm,sub_eq_zero] at m
  have n : P 0 = y-x := by simp [P,h.start,I]
  rw [← m.trans n]
  change _ = ((q t y - q t x) * Real.exp (-I t)) * Real.exp (I t)
  rw [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

theorem PathsOf.spatial (t x : ℝ) :
    HasDerivAt (q t) (jacobian v q t x) x := by
  let F (y : ℝ) := Real.exp (∫ r in (0:ℝ)..t, pathSlope v q x y r)
  have f : Continuous F :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (slope_path k h x) 0 t).rexp
  have e : F x = jacobian v q t x := by simp only [F,pathSlope,sample_eq,jacobian]
  rw [← e,hasDerivAt_iff_tendsto_slope]
  apply ((f.tendsto x).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_field,h.increment k d,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hy)]

end

/-! ## Smooth periodic characteristics with a positive Jacobian -/

section
open Smoothing ArcGauge Evolution
variable {a b c t s x y r m κ : ℝ} {X V Y : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {u v w q : ℝ → ℝ → ℝ} {j i : ℕ}

open scoped NNReal

theorem derivative_smooth (e : ContDiff ℝ ∞ (Function.uncurry u)) :
    ContDiff ℝ ∞ (Function.uncurry (fun t => deriv (u t))) := by
  have l : ContDiff ℝ ∞ (Function.uncurry (fun z : ℝ × ℝ => u z.1)) :=
    e.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact (l.fderiv (m:=∞) (n:=∞) contDiff_snd (by simp)).clm_apply (contDiff_const (c:=(1:ℝ)))

theorem spatial_d (e : ContDiff ℝ ∞ (Function.uncurry u)) (t x : ℝ) :
    HasDerivAt (u t) (deriv (u t) x) x := by
  have c : ContDiff ℝ ∞ (u t) := e.comp (contDiff_const.prodMk contDiff_id)
  exact (c.differentiable (by simp) x).hasDerivAt

theorem jacobian_order (c : ContDiff ℝ j (Function.uncurry v))
    (h : ContDiff ℝ j (Function.uncurry q)) :
    ContDiff ℝ j (Function.uncurry (jacobian v q)) := by
  let G (p : (ℝ × ℝ) × ℝ) := v p.2 (q p.2 p.1.2)
  have g : ContDiff ℝ j G :=
    c.comp (contDiff_snd.prodMk (h.comp (contDiff_snd.prodMk contDiff_fst.snd)))
  exact (finite_integral g (contDiff_const (c:=0)) contDiff_fst).exp

theorem PathsOf.smooth (h : PathsOf u q) (e : ContDiff ℝ ∞ (Function.uncurry u)) :
    ContDiff ℝ ∞ (Function.uncurry q) := by
  apply contDiff_infty.mpr
  intro i
  induction i with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact h.cont
  | succ i ih =>
    have v : ContDiff ℝ i (fun z : ℝ × ℝ => u z.1 (q z.1 z.2)) :=
      (contDiff_infty.mp e i).comp (contDiff_fst.prodMk ih)
    have f := derivative_smooth e
    have w := jacobian_order (contDiff_infty.mp f i) ih
    exact contDiffOn_univ.mp (Departure.Strip.joint_step isOpen_univ
      (fun z _ => h.rate z.1 z.2) (fun z _ => h.spatial f.continuous (spatial_d e) z.1 z.2)
      v.contDiffOn w.contDiffOn)

theorem bounds_by_period (c : Continuous (Function.uncurry u))
    (d : ∀ t, Function.Periodic (u t) (2*π)) (T : ℝ) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc (-T) T, ∀ x, ‖u t x‖ ≤ K := by
  obtain ⟨C,h⟩ := ((isCompact_Icc (a:=-T) (b:=T)).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=2*π))).exists_bound_of_continuousOn c.continuousOn
  refine ⟨⟨|C|,abs_nonneg _⟩,?_⟩
  intro t w x
  obtain ⟨y,j,k⟩ := (d t).exists_mem_Ico₀ cycle_pos x
  rw [k]
  exact (h (t,y) ⟨w,Ico_subset_Icc_self j⟩).trans (le_abs_self _)

theorem periodic_bounds (e : ContDiff ℝ ∞ (Function.uncurry u))
    (p : ∀ t, Function.Periodic (u t) (2*π)) : StripBounds u := by
  refine ⟨e.continuous,fun T _ => ?_⟩
  obtain ⟨L,h⟩ := bounds_by_period e.continuous p T
  obtain ⟨K,k⟩ := bounds_by_period (derivative_smooth e).continuous
    (fun t => cyclic_d (p t)) T
  exact ⟨L,K,fun t w => ⟨h _ w,lipschitzWith_of_nnnorm_deriv_le
    (fun x => (spatial_d e t x).differentiableAt) (k t w)⟩⟩

theorem smooth_characteristics (e : ContDiff ℝ ∞ (Function.uncurry u))
    (p : ∀ t, Function.Periodic (u t) (2*π)) :
    ∃ q, PathsOf u q ∧ ContDiff ℝ ∞ (Function.uncurry q) ∧
      (∀ t x, 0 < deriv (q t) x) ∧ (∀ t x, q t (x+2*π) = q t x + 2*π) ∧
      ∀ t, Function.Surjective (q t) := by
  have d := periodic_bounds e p
  obtain ⟨q,h⟩ := d.solve
  have v := h.shift d p
  refine ⟨q,h,h.smooth e,?_,v,fun t => onto_lift (h.cont.uncurry_left t) (v t)⟩
  intro t x
  rw [(h.spatial (derivative_smooth e).continuous (spatial_d e) t x).deriv]
  exact Real.exp_pos _

end

end NormalFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.NormalFlow.StripBounds.solve
#print axioms MigrationGeometry.Carrier.NormalFlow.PathsOf.shift
#print axioms MigrationGeometry.Carrier.NormalFlow.PathsOf.increment
#print axioms MigrationGeometry.Carrier.NormalFlow.PathsOf.spatial
#print axioms MigrationGeometry.Carrier.NormalFlow.PathsOf.smooth
#print axioms MigrationGeometry.Carrier.NormalFlow.smooth_characteristics
