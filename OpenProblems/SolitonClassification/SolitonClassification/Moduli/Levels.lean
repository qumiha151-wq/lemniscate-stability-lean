import SolitonClassification.Moduli.Continuation

/-! # Dimension drop at fixed energy or fixed period -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting

/-- Near a regular point of a level set, the four remaining coordinates
determine the length analytically. The local uniqueness statement is in
the ambient space and therefore also applies to arbitrary subsets. -/
theorem vertical_graph {f : Signature → ℝ} (a : ContDiff ℝ ω f) {p : Signature}
    (k : ∃ d : ℝ, 0<d ∧
      HasDerivAt (fun t => f (Shooting.attach (Shooting.cut p) t)) d (p 0)) :
    VerticalGraph f p := by
  obtain ⟨d,pos,j⟩ := k
  have att : ContDiff ℝ ω (fun z : Quad × ℝ => Shooting.attach z.1 z.2) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [Shooting.attach] <;> fun_prop
  let H (z : Quad × ℝ) :=
    f (Shooting.attach (Shooting.cut p + z.1) (p 0 + z.2)) - f p
  have shift : ContDiff ℝ ω (fun z : Quad × ℝ => (Shooting.cut p + z.1,p 0 + z.2)) := by
    fun_prop
  have smooth : ContDiff ℝ ω H := (a.comp (att.comp shift)).sub contDiff_const
  have origin : H 0=0 := by
    change f (Shooting.attach (Shooting.cut p + 0) (p 0 + 0)) - f p=0
    rw [add_zero,add_zero,attach_cut,sub_self]
  have slope : HasFDerivAt (fun y => H (0,y)) (d • (1 : Op ℝ)) 0 := by
    have j' : HasDerivAt (fun t => f (Shooting.attach (Shooting.cut p) t)) d (p 0+0) := by
      rw [add_zero];exact j
    have v := (j'.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add (p 0))).sub_const (f p)
    simp only [Function.comp_def,mul_one] at v
    have e : ContinuousLinearMap.toSpanSingleton ℝ d=d • (1 : Op ℝ) := by
      apply ContinuousLinearMap.ext
      intro u
      exact mul_comm _ _
    change HasFDerivAt (fun y =>
      f (Shooting.attach (Shooting.cut p + 0) (p 0 + y)) - f p) (d • (1 : Op ℝ)) 0
    rw [add_zero,← e]
    exact v.hasFDerivAt
  obtain ⟨w,_,b,u,v⟩ := implicit_vector smooth.contDiffAt.analyticAt origin slope
    (smul_bijective pos.ne' isUnit_one)
  have h : AnalyticAt ℝ (fun x => x-Shooting.cut p) (Shooting.cut p) :=
    analyticAt_id.sub analyticAt_const
  have l : AnalyticAt ℝ w (Shooting.cut p-Shooting.cut p) := by simpa using b
  have r : Tendsto (fun x => x-Shooting.cut p) (𝓝 (Shooting.cut p)) (𝓝 0) := by
    simpa using h.continuousAt.tendsto
  have an : AnalyticAt ℝ (fun x => p 0+w (x-Shooting.cut p)) (Shooting.cut p) :=
    analyticAt_const.add (l.comp (f:=fun x => x-Shooting.cut p) h)
  refine ⟨fun x => Shooting.attach x (p 0+w (x-Shooting.cut p)),?_,?_,?_⟩
  · exact (att.contDiffAt.comp _ (contDiffAt_id.prodMk an.contDiffAt)).analyticAt
  · filter_upwards [r.eventually u] with x e
    change f (Shooting.attach (Shooting.cut p + (x-Shooting.cut p))
      (p 0+w (x-Shooting.cut p))) - f p=0 at e
    rw [add_sub_cancel] at e
    exact ⟨cut_attach _ _,sub_eq_zero.mp e⟩
  · have near : Tendsto (fun q : Signature => (Shooting.cut q-Shooting.cut p,q 0-p 0))
        (𝓝 p) (𝓝 0) := by
      have c : Continuous (fun q : Signature => (Shooting.cut q-Shooting.cut p,q 0-p 0)) :=
        (Families.cut_smooth.continuous.sub continuous_const).prodMk
          ((continuous_apply _).sub continuous_const)
      simpa only [sub_self,Prod.mk_zero_zero] using c.tendsto p
    filter_upwards [near.eventually v] with q e
    intro eq
    change f (Shooting.attach (Shooting.cut p + (Shooting.cut q-Shooting.cut p))
      (p 0+(q 0-p 0))) - f p=0 → w (Shooting.cut q-Shooting.cut p)=q 0-p 0 at e
    rw [add_sub_cancel,add_sub_cancel,attach_cut] at e
    rw [e (sub_eq_zero.mpr eq),add_sub_cancel,attach_cut]

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

variable {p : Signature}

/-- The orbit is fixed when the proposed period varies. The derivative
contains the total bending even if the curvature at the endpoint vanishes. -/
theorem action_rate (k : p∈returns) :
    ∃ d : ℝ, 0<d ∧ HasDerivAt
      (fun t => action (Shooting.attach (Shooting.cut p) t)) d (p 0) := by
  have c : Continuous (fun s => (route p s .k)^2) := by
    obtain ⟨m,a,rfl⟩ := realizes k.1 k.2
    rw [from_anchor a]
    exact m.curve.continuous_k.fun_pow 2
  have h : 0 < ∫ s in (0:ℝ)..p 0,(route p s .k)^2 :=
    lt_of_lt_of_le (mul_pos k.1 (Real.sqrt_pos.2 (by norm_num))) (bending_lower_returns k)
  have e : (fun t => action (Shooting.attach (Shooting.cut p) t)) =
      (fun t => t * ∫ s in (0:ℝ)..t,(route p s .k)^2) := by
    funext t
    rw [action,same_route (cut_attach (Shooting.cut p) t)]
    rfl
  rw [e]
  have d : HasDerivAt (fun t => ∫ s in (0:ℝ)..t,(route p s .k)^2)
      ((route p (p 0) .k)^2) (p 0) :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  refine ⟨_,?_,(hasDerivAt_id' (p 0)).mul d⟩
  exact add_pos_of_pos_of_nonneg (mul_pos one_pos h) (mul_nonneg k.1.le (sq_nonneg _))

theorem length_rate (_k : p∈returns) :
    ∃ d : ℝ, 0<d ∧ HasDerivAt
      (fun t => Shooting.attach (Shooting.cut p) t 0) d (p 0) :=
  ⟨1,one_pos,hasDerivAt_id' (p 0)⟩

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

variable {M : ℝ} {p : Signature} {S : Set Signature}

variable {f : Signature → ℝ} {c : ℝ}

/-- The contradiction uses only positivity, proper control of period
on returns, and transversality to the period direction. -/
structure Observable (f : Signature → ℝ) : Prop where
  analytic : ContDiff ℝ ω f
  initial : ∀ p : Signature,p 0=0 → f p=0
  positive : ∀ p∈returns,0<f p
  bounded : ∀ c : ℝ,∃ M : ℝ,∀ p∈returns,f p=c → p 0≤M
  rate : ∀ p∈returns,∃ d : ℝ,0<d ∧ HasDerivAt (fun t => f (attach (Shooting.cut p) t)) d (p 0)

theorem action_observable : Observable action := by
  refine ⟨action_analytic,fun p e => by rw [action,e,zero_mul],?_,?_,fun _ => action_rate⟩
  · intro p k
    exact lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (sq_pos_of_pos k.1))
      (action_lower_returns k)
  · exact fun c => ⟨c+1,fun p i t => t ▸ length_estimate_returns i⟩

theorem period_observable : Observable (fun p => p 0) :=
  ⟨contDiff_apply _ _ _,fun _ e => e,fun _ e => e.1,fun c => ⟨c,fun _ _ e => e.le⟩,
    fun _ => length_rate⟩

theorem Observable.drop (h : Observable f) (t : Tiles (Box 4) S)
    (a : S ⊆ returns) (e : ∀ p∈S,f p=c) : Tiles (Box 3) S := by
  have v (p : Signature) (k : p∈returns) := vertical_graph h.analytic (h.rate p k)
  refine t.mono fun A u b => ?_
  rcases b.graph_rank (f:=f) (fun _ i _ j => (e _ (u j)).trans (e _ (u i)).symm)
    (fun _ i => v _ (a (u i))) with r|⟨p,i,m⟩
  · exact r
  have l := e p (u i)
  rw [l] at m
  obtain ⟨M,y⟩ := h.bounded c
  have d := no_full_level h.analytic.continuous h.initial
    (lt_of_lt_of_eq (h.positive _ (a (u i))) l) v y
  have w : p∈fullLevel f c :=
    ⟨a (u i),l,m.mono fun _ j k => (a (u (j k))).2⟩
  exact (notMem_empty p (d ▸ w)).elim

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

variable {M : ℝ} {p : Signature} {S : Set Signature}

variable {f : Signature → ℝ} {c : ℝ}

theorem Admissible.level (a : Admissible S) (h : Observable f) (c : ℝ) :
    Tiles (Box 3) {p | p∈S ∧ f p=c} := by
  have b : Admissible {p | p∈S ∧ f p=c} :=
    a.restrict fun _ => Decides.equal h.analytic contDiff_const
  have u : {p | p∈S ∧ f p=c} ⊆ returns :=
    fun p i => ⟨(b.valid p i).1,(b.valid p i).2.1⟩
  obtain ⟨M,k⟩ := h.bounded c
  exact h.drop (b.partition (M:=M) (fun _ e => k _ (u e) e.2)) u (fun _ e => e.2)

theorem Admissible.energy_slice (a : Admissible S) (c : ℝ) :
    Tiles (Box 3) (fiber S c) := a.level action_observable c

theorem Admissible.period_slice (a : Admissible S) (c : ℝ) :
    Tiles (Box 3) {p | p∈S ∧ p 0=c} := a.level period_observable c

theorem rigid_energy_fiber (c : ℝ) :
    (fiber portraits c).Countable ↔ (fiber portraits c).Finite :=
  (image_tests.energy_slice c).countable_iff_finite

theorem fixed_energy_and_turn (c : ℝ) (m : ℤ) :
    Tiles (Box 3) (fiber (turns portraits m) c) ∧
    Tiles (Box 3) (fiber (turns base m) c) ∧
    Tiles (Box 3) (fiber (turns {p | Canonical p} m) c) :=
  ⟨(image_tests.turns m).energy_slice c,(primitive_tests.turns m).energy_slice c,
    (directed_tests.turns m).energy_slice c⟩

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.vertical_graph
#print axioms ClosedSimilarity.Preparation.action_rate
#print axioms ClosedSimilarity.Preparation.length_rate
#print axioms ClosedSimilarity.Preparation.action_observable
#print axioms ClosedSimilarity.Preparation.period_observable
#print axioms ClosedSimilarity.Preparation.Observable.drop
#print axioms ClosedSimilarity.Preparation.Admissible.level
#print axioms ClosedSimilarity.Preparation.Admissible.energy_slice
#print axioms ClosedSimilarity.Preparation.Admissible.period_slice
#print axioms ClosedSimilarity.Preparation.rigid_energy_fiber
#print axioms ClosedSimilarity.Preparation.fixed_energy_and_turn
