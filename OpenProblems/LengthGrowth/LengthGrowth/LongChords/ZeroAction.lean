import LengthGrowth.LongChords.ZeroChordTests

/-! # Regular velocity in a fixed band of scales -/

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
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

open Equation

def workAt (k d m h : ℝ) (f g V Z : ℝ → ℝ) :=
  pair (testFn k d m h f g) V+pair (testFn k d m h g f) Z

def regular (k d : ℝ) (τ μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s h) :=
  workAt k d (μ s) h (canon Y₁ s) (canon Y₂ s)
    (regularR τ μ Y₁ Y₂ (fieldX μ Y₁ Y₂) s)
    (regularR τ μ Y₁ Y₂ (fieldY μ Y₁ Y₂) s)

theorem work_eq (l : 0<k) (e : 0<d) (i : Continuous f) (j : Continuous g)
    (p : Periodic f) (q : Periodic g) (u : Continuous V) (v : Continuous Z)
    (a : Periodic V) (b : Periodic Z) (m h) :
    workAt k d m h f g V Z=total (push k d m f g h V Z) := by
  have r := cforce l e i j m h
  have t := cforce l e j i m h
  rw [workAt,testFn,testFn,Balance.adj_pair r u (per_force p q k d m h) a,
    Balance.adj_pair t v (per_force q p k d m h) b]
  unfold pair push total
  erw [intervalIntegral.integral_add ((r.mul (secant_cont u h)).intervalIntegrable ..)
    ((t.mul (secant_cont v h)).intervalIntegrable ..)]
  rfl

theorem regular_loop (z₂ : Cohort ps c) (J n) (i : s∈unitSeg) :
    Periodic (finiteR z₂ J n s) := by
  let w := Angular.frameAt z₂ J n s i
  let a := dataAt (ps n) ((ps n).phys s)
  have p : Periodic w.p :=
    a.density.periodic ((path (z₂.smooth n)).offset ((ps n).phys s)) a.pp
  rw [finite_eq z₂ J n i]
  change Periodic (fun x => (ps n).alpha s*w.U₀ x)
  intro x
  simp only [Axis.U₀,Axis.energy,bend,p x,w.pg x,w.pu x,w.pf x,w.pn x,w.pt x]

theorem action_pass (l : 0<k) (e : 0<d) (i : 0<h) (a : Limit z₁ τ μ Y₁ Y₂) :
    Passage (fun n t => Finite.action z₁ k d n t h) (fun t => regular k d τ μ Y₁ Y₂ t h) := by
  have p := position_ct z₁ first
  have q := position_ct z₁ Geometry.second
  have r := a.moving_tests (L:=first) (.inl ⟨rfl,rfl⟩)
    (test_rule l e i a a.fst a.snd p q)
  have t := a.moving_tests (L:=Geometry.second) (.inr ⟨rfl,rfl⟩)
    (test_rule l e i a a.snd a.fst q p)
  apply (r.add t).congr _ EventuallyEq.rfl
  intro n u y
  exact work_eq l e (continuousOn_univ.mp (slice_ct (p n) y)) (continuousOn_univ.mp (slice_ct (q n) y))
    (a.fst.finite n u y).periodic (a.snd.finite n u y).periodic
    (finite_limit z₁ first n y).ct (finite_limit z₁ Geometry.second n y).ct
    (regular_loop z₁ first n y) (regular_loop z₁ Geometry.second n y) (sampleMass (ps n) u) h
end Cap

end

/-! ## Passing a bounded integrand through a band of scales -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

open Equation

theorem clock_read (o : Strip t s) (f : ℝ → ℝ) :
    (∫ x in Ioc t s,f x ∂clockVol)=∫ x in t..s,f x := by
  rw [clockVol,Measure.restrict_restrict_of_subset (Ioc_subset_Ioc o.left o.right),
    intervalIntegral.integral_of_le o.ord]

theorem clock_bound (o : Strip t s) (p : ∀ x∈unitSeg,|f x|≤B) : |∫ x in t..s,f x|≤B := by
  rw [←Real.norm_eq_abs]
  have v : 0≤B := (abs_nonneg _).trans (p _ o.start)
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C:=B) ?_)
  · rw [abs_of_nonneg (sub_nonneg.mpr o.ord)]
    exact mul_le_of_le_one_right v (by linarith [o.left,o.right])
  intro x w
  rw [uIoc_of_le o.ord] at w
  rw [Real.norm_eq_abs]
  exact p x (o.inc (Ioc_subset_Icc_self w))

theorem Band.pass {V : ℕ → ℝ → ℝ} (r₀ : Band a b)
    (p : ∀ n,ContinuousOn (V n) (Ioi 0)) (u : ∀ n,∀ h∈Icc a b,|V n h|≤B)
    (r : ∀ h,0<h → Tendsto (fun n => V n h) atTop (𝓝 (f h))) :
    Tendsto (fun n => logInt a b (V n)) atTop (𝓝 (logInt a b f)) := by
  simp only [logInt,intervalIntegral.integral_of_le r₀.ord]
  refine tendsto_integral_of_dominated_convergence (fun _ => B/a)
    (fun n => ((intervalIntegrable_iff_integrableOn_Ioc_of_le r₀.ord).mp
      (r₀.int (p n))).aestronglyMeasurable)
    (integrableOn_const measure_Ioc_lt_top.ne) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with h z
    have i := Ioc_subset_Icc_self z
    have v : 0<h := r₀.inc i
    rw [Real.norm_eq_abs,abs_div,abs_of_pos v]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) r₀.pos i.1).trans
      (div_le_div_of_nonneg_right (u n h i) r₀.pos.le)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with h z
  exact (r h (r₀.pos.trans z.1)).div_const _

theorem work_limit (l : 0<k) (e : 0<d) (i : 0<h) (o : Strip t s)
    (a : Limit z₁ τ μ Y₁ Y₂) :
    Tendsto (fun n => during t s (Finite.action z₁ k d n) h) atTop
      (𝓝 (during t s (regular k d τ μ Y₁ Y₂) h)) := by
  have r := (action_pass l e i a).sets (Ioc t s) measurableSet_Ioc
  simp only [clock_read o] at r
  exact r
end Cap

end

/-! ## The regular term passes to the limit on each band -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

open Equation

def allowanceR (T M c k d a : ℝ) :=
  ((1/k/d+1/k/d)/a)*√(2*|Axis.shortCost (limitSize c M) (T+M^2)|)

theorem term_cap (l : 0<k) (e : 0<d) (i : 0<a) (r : a≤h)
    (z₂ : Cohort ps c) (J n) (t : s∈unitSeg) (p : Continuous f) (q : Continuous g) (m) :
    |pair (testFn k d m h f g) (finiteR z₂ J n s)|≤allowanceR T M c k d a := by
  have x := finite_limit z₂ J n t
  have z (y) : |testFn k d m h f g y|≤(1/k/d+1/k/d)/a := by
    rw [testFn,Balance.adj,abs_div,abs_of_pos (i.trans_le r)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) i r).trans
      (div_le_div_of_nonneg_right ((abs_sub _ _).trans
        (add_le_add (grad_cap l e _ _) (grad_cap l e _ _))) i.le)
  exact (pair_abs (Balance.adj_cont (cforce l e p q m h) h) x.ct (fun y _ => z y)).trans
    (mul_le_mul_of_nonneg_left (x.total_cap (z₂.small n)) (by positivity))

theorem action_cap (l : 0<k) (e : 0<d) (i : 0<a) (r : a≤h) (y : Limit z₁ τ μ Y₁ Y₂)
    (n) (t : s∈unitSeg) :
    |Finite.action z₁ k d n s h|≤allowanceR T M c k d a+allowanceR T M c k d a := by
  have p := continuousOn_univ.mp (slice_ct (position_ct z₁ first n) t)
  have q := continuousOn_univ.mp (slice_ct (position_ct z₁ Geometry.second n) t)
  rw [Finite.action,←work_eq l e p q (y.fst.finite _ _ t).periodic (y.snd.finite _ _ t).periodic
    (finite_limit z₁ first n t).ct (finite_limit z₁ Geometry.second n t).ct
    (regular_loop z₁ first n t) (regular_loop z₁ Geometry.second n t),workAt]
  exact (abs_add_le _ _).trans (add_le_add
    (term_cap l e i r z₁ first n t p q _) (term_cap l e i r z₁ Geometry.second n t q p _))

theorem work_band (l : 0<k) (e : 0<d) (o : Strip t s) (v : Band a b) (y : Limit z₁ τ μ Y₁ Y₂) :
    Tendsto (fun n => logInt a b (during t s (Finite.action z₁ k d n))) atTop
      (𝓝 (logInt a b (during t s (regular k d τ μ Y₁ Y₂)))) :=
  v.pass (fun n => during_ct o (Finite.action_ct z₁ l e n))
    (fun n _ i => clock_bound o (fun _ p => action_cap l e v.pos i.1 y n p))
    (fun _ i => work_limit l e i o y)

end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.action_pass
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.Band.pass
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.work_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.work_band
