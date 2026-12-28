import LengthGrowth.LongChords.ZeroPrimitives

/-! # BV positions and uniform convergence in spatial L¹ -/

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

theorem increasing_selection {u : ℕ → ℝ → ℝ}
    (i : ∀ n,Monotone (u n)) (b : ∀ x,∃ M,∀ n,|u n x|≤M) :
    ∃ j : ℕ → ℕ,StrictMono j ∧ ∃ v : ℝ → ℝ,Monotone v ∧
      ∀ x,Tendsto (fun n => u (j n) x) atTop (𝓝 (v x)) := by
  choose B r using b
  have k := isCompact_pi_infinite (s:=fun x : ℝ => Icc (-B x) (B x)) (fun _ => isCompact_Icc)
  obtain ⟨v,_,h⟩ := k.exists_mapClusterPt (u:=u) (f:=atTop)
    (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall fun n x => abs_le.mp (r x n))))
  have m : Monotone v := by
    intro x y p
    by_contra! a
    have e : ∀ᶠ f in 𝓝 v,f y<f x := (continuous_apply y).continuousAt.eventually_lt
      (continuous_apply x).continuousAt a
    obtain ⟨n,l⟩ := (h.frequently e).exists
    exact l.not_ge (i n p)
  let D := Set.range ((↑) : ℚ → ℝ) ∪ {x | ¬ContinuousAt v x}
  have c : Countable D := ((countable_range _).union m.countable_not_continuousAt).to_subtype
  let g (f : ℝ → ℝ) (x : D) := f x
  have a : Continuous g := continuous_pi fun x => continuous_apply _
  have l : MapClusterPt (g v) atTop (g ∘ u) := by
    rw [mapClusterPt_iff_frequently]
    exact fun s z => h.frequently (a.continuousAt z)
  obtain ⟨j,s,t⟩ := l.tendsto_subseq
  have exact_on (x) (p : x∈D) : Tendsto (fun n => u (j n) x) atTop (𝓝 (v x)) :=
    tendsto_pi_nhds.mp t ⟨x,p⟩
  refine ⟨j,s,v,m,fun x => ?_⟩
  by_cases p : x∈D
  · exact exact_on x p
  have e : ContinuousAt v x := by_contra fun z => p (Or.inr z)
  have q (y : ℚ) := exact_on y (Or.inl (mem_range_self y))
  rw [tendsto_order]
  constructor
  · intro d z
    obtain ⟨δ,u₁,v₁⟩ := Metric.eventually_nhds_iff.mp (e.eventually (lt_mem_nhds z))
    obtain ⟨y,f,k⟩ := exists_rat_btwn (show x-δ<x by linarith)
    have a₁ : d<v y := v₁ (by rw [Real.dist_eq,abs_lt];constructor <;> linarith)
    exact ((q y).eventually (lt_mem_nhds a₁)).mono fun n w => w.trans_le (i _ k.le)
  · intro d z
    obtain ⟨δ,u₁,v₁⟩ := Metric.eventually_nhds_iff.mp (e.eventually (gt_mem_nhds z))
    obtain ⟨y,f,k⟩ := exists_rat_btwn (show x<x+δ by linarith)
    have a₁ : v y<d := v₁ (by rw [Real.dist_eq,abs_lt];constructor <;> linarith)
    exact ((q y).eventually (gt_mem_nhds a₁)).mono fun n w => (i _ f.le).trans_lt w

end

/-! ## A periodic bounded variation class -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {f g q l : ℝ → ℝ} {u₀ : ℕ → ℝ → ℝ}

structure Major (A : ℝ) (f g : ℝ → ℝ) : Prop where
  diff : ∀ {x y},x≤y → |f y-f x|≤g y-g x
  start : g 0=0
  shift : ∀ x,g (x+1)-g x≤A

structure BV (A B : ℝ) (f : ℝ → ℝ) : Prop where
  periodic : Periodic f
  bound : ∀ x,|f x|≤B
  control : ∃ g,Major A f g

theorem Axis.major (w : Axis K ε m) : Major K w.X (prim w.g) := by
  refine ⟨fun h => w.variation_majorant h,by simp [prim],fun x => ?_⟩
  rw [prim_inc w.cg,w.pg.intervalIntegral_add_eq x 0,zero_add]
  exact w.length

namespace Major
variable (e : Major A f g)
include e

theorem mono : Monotone g :=
  fun _ _ j => sub_nonneg.mp ((abs_nonneg _).trans (e.diff j))

theorem plus : Monotone (fun y => f y+g y) := by
  intro x y i
  dsimp
  linarith only [(abs_le.mp (e.diff i)).1]

theorem bound (n : ℕ) : g n≤n*A ∧ -(n*A)≤g (-n) := by
  induction n with
  | zero => simp [e.start]
  | succ n ih =>
    have y := e.shift (-((n:ℝ)+1))
    rw [show -((n:ℝ)+1)+1= -n by ring] at y
    push_cast
    constructor <;> linarith only [ih,e.shift n,y]

theorem variation (a b : ℝ) : eVariationOn f (Icc a b)≤ENNReal.ofReal (g b-g a) := by
  have h := (e.mono.monotoneOn univ).eVariationOn_eq (mem_univ a) (mem_univ b)
  rw [univ_inter] at h
  rw [←h,eVariationOn]
  refine iSup_le fun p => ?_
  apply le_trans _ (eVariationOn.sum_le (n:=p.1) p.2.2.1 p.2.2.2)
  apply Finset.sum_le_sum
  intro i _
  rw [edist_dist,edist_dist,Real.dist_eq,Real.dist_eq]
  exact ENNReal.ofReal_mono (le_trans (e.diff (p.2.2.1 (Nat.le_succ i))) (le_abs_self _))

end Major

namespace BV
variable (e : BV A B f)
include e

theorem localBV : LocallyBoundedVariationOn f univ := by
  obtain ⟨g,r⟩ := e.control
  intro a b _ _
  rw [univ_inter]
  exact ne_of_lt ((r.variation a b).trans_lt ENNReal.ofReal_lt_top)

theorem variation : eVariationOn f unitSeg≤ENNReal.ofReal A := by
  obtain ⟨g,r⟩ := e.control
  exact (r.variation _ _).trans (ENNReal.ofReal_mono (by simpa using r.shift 0))

theorem measurable : Measurable f := by
  obtain ⟨g,r⟩ := e.control
  simpa [Pi.sub_def] using r.plus.measurable.sub r.mono.measurable

theorem integrable (a b : ℝ) : IntervalIntegrable f volume a b := by
  obtain ⟨g,r⟩ := e.control
  simpa [Pi.sub_def] using (r.plus.intervalIntegrable.sub r.mono.intervalIntegrable :
    IntervalIntegrable ((fun y => f y+g y)-g) volume a b)

end BV

end

/-! ## Compactness of spatial slices without a uniform spatial modulus -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {f g q l : ℝ → ℝ} {u₀ : ℕ → ℝ → ℝ}

theorem bv_selection (e : ∀ n,BV A b (u₀ n)) :
    ∃ j : ℕ → ℕ,StrictMono j ∧ ∃ f,BV A b f ∧
      ∀ x,Tendsto (fun n => u₀ (j n) x) atTop (𝓝 (f x)) := by
  choose g a using fun n => (e n).control
  have z (x) : ∃ C,∀ n,|g n x|≤C := by
    obtain ⟨k,h⟩ := exists_nat_gt |x|
    obtain ⟨m,l⟩ := abs_lt.mp h
    exact ⟨k*A,fun n => abs_le.mpr ⟨((a n).bound k).2.trans ((a n).mono m.le),
      ((a n).mono l.le).trans ((a n).bound k).1⟩⟩
  obtain ⟨j,l,r,i,p⟩ := increasing_selection (fun n => (a n).mono) z
  have d (x) : ∃ C,∀ n,|u₀ (j n) x+g (j n) x|≤C := by
    obtain ⟨C,w⟩ := z x
    exact ⟨b+C,fun n => (abs_add_le _ _).trans (add_le_add ((e _).bound x) (w _))⟩
  obtain ⟨k,v,s,_,q⟩ := increasing_selection (fun n => (a (j n)).plus) d
  let f (x) := s x-r x
  have t (x) : Tendsto (fun n => g (j (k n)) x) atTop (𝓝 (r x)) := (p x).comp v.tendsto_atTop
  have w (x) : Tendsto (fun n => u₀ (j (k n)) x) atTop (𝓝 (f x)) := by
    simpa [f] using (q x).sub (t x)
  refine ⟨j ∘ k,l.comp v,f,⟨?_,?_,r,?_,?_,?_⟩,w⟩
  · intro x
    exact tendsto_nhds_unique (w _) ((w x).congr' (Eventually.of_forall fun n =>
      ((e _).periodic x).symm))
  · exact fun x => le_of_tendsto (w x).abs (Eventually.of_forall fun _ => (e _).bound x)
  · intro x y h
    exact le_of_tendsto_of_tendsto' ((w y).sub (w x)).abs ((t y).sub (t x))
      fun _ => (a _).diff h
  · exact tendsto_nhds_unique (t _) (tendsto_const_nhds.congr' (Eventually.of_forall
      fun _ => (a _).start.symm))
  · exact fun x => le_of_tendsto ((t _).sub (t x)) (Eventually.of_forall fun _ => (a _).shift x)

end

/-! ## The primitive fixes the limit up to a null set -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {f g q l : ℝ → ℝ} {u₀ : ℕ → ℝ → ℝ}

def gap (f g : ℝ → ℝ) := total (fun x => |f x-g x|)

theorem bv_unique (i : BV A b f) (j : BV A b g)
    (k : EqOn (prim f) (prim g) unitSeg) :
    f =ᵐ[volume.restrict (Ioc 0 1)] g := by
  rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [i.localBV.ae_differentiableAt,j.localBV.ae_differentiableAt,
    show ∀ᵐ x : ℝ,x≠1 by rw [ae_iff];simp] with x r s t u
  have n : prim f =ᶠ[𝓝 x] prim g := k.eventuallyEq_of_mem
    (Icc_mem_nhds u.1 (u.2.lt_of_ne t))
  have a : HasDerivAt (prim f) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (i.integrable _ _)
      i.measurable.stronglyMeasurable.stronglyMeasurableAtFilter r.continuousAt
  have c : HasDerivAt (prim g) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (j.integrable _ _)
      j.measurable.stronglyMeasurable.stronglyMeasurableAtFilter s.continuousAt
  exact (a.congr_of_eventuallyEq n.symm).unique c

theorem bv_prim (i : ∀ n,BV A b (u₀ n))
    (k : ∀ x,Tendsto (fun n => u₀ n x) atTop (𝓝 (f x))) (u : x∈unitSeg) :
    Tendsto (fun n => prim (u₀ n) x) atTop (𝓝 (prim f x)) := by
  simp only [prim,intervalIntegral.integral_of_le u.1]
  exact tendsto_integral_of_dominated_convergence (fun _ => b)
    (fun n => (i n).measurable.aestronglyMeasurable) (integrableOn_const
      (hs:=measure_Ioc_lt_top.ne)) (fun n => Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs];exact (i n).bound y) (Eventually.of_forall k)

theorem bv_gap (i : ∀ n,BV A b (u₀ n)) (j : BV A b g)
    (k : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1),Tendsto (fun n => u₀ n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => gap (u₀ n) g) atTop (𝓝 0) := by
  simp only [gap,total,intervalIntegral.integral_of_le zero_le_one]
  have h := tendsto_integral_of_dominated_convergence
    (μ:=volume.restrict (Ioc (0:ℝ) 1)) (F:=fun n x => |u₀ n x-g x|) (f:=fun _ => (0:ℝ))
    (fun _ => b+b) (fun n => (continuous_abs.measurable.comp ((i n).measurable.sub j.measurable)).aestronglyMeasurable)
    (integrableOn_const (hs:=measure_Ioc_lt_top.ne))
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub _ _).trans (add_le_add ((i n).bound x) (j.bound x)))
    (k.mono fun x y => by simpa using (y.sub_const (g x)).abs)
  simpa using h

end

/-! ## Convergence at arbitrary sequences of times -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {R₁ R₂ : ℕ → ℝ → ℝ → ℝ} {G H Y₀ : ℝ → ℝ → ℝ}
variable {j : ℕ → ℕ} {σ : ℕ → ℝ}

theorem subseq_limit {E : Type} {l : Filter E} {f : ℕ → E}
    (h : ∀ j : ℕ → ℕ,Tendsto j atTop atTop → ∃ k : ℕ → ℕ,
      Tendsto (fun n => f (j (k n))) atTop l) : Tendsto f atTop l := by
  intro S e
  by_contra r
  have m : ∃ᶠ n in atTop,f n∉S := by
    intro d
    exact r (show ∀ᶠ i in atTop,f i∈S from d.mono fun _ h => not_not.mp h)
  choose j q a using frequently_atTop.mp m
  obtain ⟨k,t⟩ := h j (tendsto_atTop_mono (f:=id) q tendsto_id)
  obtain ⟨n,w⟩ := (t.eventually (show ∀ᶠ z in l,z∈S from e)).exists
  exact a _ w

structure Trace (A b : ℝ) (R₁ : ℕ → ℝ → ℝ → ℝ) (H : ℝ → ℝ → ℝ) : Prop where
  finite : ∀ n,∀ s∈unitSeg,BV A b (R₁ n s)
  bv : ∀ s∈unitSeg,BV A b (H s)
  reads : Reads R₁ (fun s => prim (H s))

theorem Reads.lift (v : Reads R₁ G) (r : ∀ n,∀ s∈unitSeg,BV A b (R₁ n s)) :
    ∃ H,Trace A b R₁ H := by
  have t (s) (e : s∈unitSeg) : ∃ f,BV A b f ∧ EqOn (prim f) (G s) unitSeg := by
    obtain ⟨k,m,f,l,w⟩ := bv_selection (fun n => r n _ e)
    refine ⟨f,l,fun x h => tendsto_nhds_unique (bv_prim (fun n => r (k n) _ e) w h) ?_⟩
    exact v m.tendsto_atTop e (fun _ => e) tendsto_const_nhds x h
  choose! H l k using t
  refine ⟨H,r,l,?_⟩
  intro j u σ s a m n x d
  dsimp only
  rw [k s a d]
  exact v u a m n x d

namespace Trace
variable (z₁ : Trace A b R₁ H)
include z₁

theorem sub (l : Tendsto j atTop atTop) : Trace A b (R₁ ∘ j) H :=
  ⟨fun _ => z₁.finite _,z₁.bv,fun {_} u => z₁.reads (l.comp u)⟩

theorem moving (l : Tendsto j atTop atTop) (u : s∈unitSeg) (v : ∀ n,σ n∈unitSeg)
    (n : Tendsto σ atTop (𝓝 s)) :
    Tendsto (fun k => gap (R₁ (j k) (σ k)) (H s)) atTop (𝓝 0) := by
  apply subseq_limit
  intro a m
  obtain ⟨k,t,f,r,w⟩ := bv_selection (fun i => z₁.finite (j (a i)) _ (v (a i)))
  have d := m.comp t.tendsto_atTop
  have e : EqOn (prim f) (prim (H s)) unitSeg := fun x h =>
    tendsto_nhds_unique
      (bv_prim (fun i => z₁.finite (j (a (k i))) _ (v _)) w h)
      (z₁.reads (l.comp d) u (fun i => v _) (n.comp d) x h)
  exact ⟨k,bv_gap (fun i => z₁.finite (j (a (k i))) _ (v _)) (z₁.bv _ u)
    ((bv_unique r (z₁.bv _ u) e).mono fun x y => y ▸ w x)⟩

end Trace

end

/-! ## Uniformity in the clock and continuity in spatial L¹ -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {R₁ R₂ : ℕ → ℝ → ℝ → ℝ} {G H Y₀ : ℝ → ℝ → ℝ}
variable {j : ℕ → ℕ} {σ : ℕ → ℝ}

namespace Trace
variable (z₁ : Trace A b R₁ H)
include z₁

theorem constant (i : s∈unitSeg) :
    Tendsto (fun n => gap (R₁ n s) (H s)) atTop (𝓝 0) :=
  z₁.moving tendsto_id i (fun _ => i) tendsto_const_nhds

omit z₁ in
theorem triangle {f g h : ℝ → ℝ} (i : BV A b f) (j : BV A b g) (k : BV A b h) :
    gap f h≤gap g f+gap g h := by
  have r := ((j.integrable 0 1).sub (i.integrable _ _)).abs
  have s := ((j.integrable 0 1).sub (k.integrable _ _)).abs
  unfold gap total
  rw [←intervalIntegral.integral_add r s]
  apply intervalIntegral.integral_mono_on zero_le_one
    ((i.integrable _ _).sub (k.integrable _ _)).abs (r.add s)
  intro x _
  simpa only [Real.dist_eq] using (dist_triangle_left (f x) (h x) (g x))

theorem ct (i : s∈unitSeg) (l : ∀ n,σ n∈unitSeg) (t : Tendsto σ atTop (𝓝 s)) :
    Tendsto (fun n => gap (H (σ n)) (H s)) atTop (𝓝 0) := by
  have a (n : ℕ) : ∃ j,n≤j ∧ gap (R₁ j (σ n)) (H (σ n))<1/((n:ℝ)+1) :=
    ((eventually_ge_atTop n).and ((z₁.constant (l n)).eventually (gt_mem_nhds
      (show (0:ℝ)<1/((n:ℝ)+1) by positivity)))).exists
  choose j u v using a
  have w := z₁.moving (tendsto_atTop_mono (f:=id) u tendsto_id) i l t
  have m := tendsto_one_div_add_atTop_nhds_zero_nat.add w
  rw [add_zero] at m
  exact squeeze_zero (fun _ => intervalIntegral.integral_nonneg zero_le_one
    fun _ _ => abs_nonneg _) (fun n => (triangle (z₁.bv _ (l n)) (z₁.finite (j n) _ (l n))
      (z₁.bv _ i)).trans (add_le_add (v n).le le_rfl)) m

theorem uniform :
    ∀ ε>0,∀ᶠ n in atTop,∀ s∈unitSeg,gap (R₁ n s) (H s)<ε := by
  intro e h
  by_contra w
  rw [eventually_atTop] at w
  push Not at w
  choose j v σ l r using w
  obtain ⟨s,i,k,m,t⟩ := isCompact_Icc.tendsto_subseq l
  have w := z₁.moving ((tendsto_atTop_mono (f:=id) v tendsto_id).comp m.tendsto_atTop)
    i (fun n => l (k n)) t
  have w' := z₁.ct i (fun n => l (k n)) t
  have y := w.add w'
  rw [add_zero] at y
  exact h.not_ge (ge_of_tendsto' y fun n => by
    have e₁ := triangle (z₁.finite (j (k n)) _ (l (k n))) (z₁.bv _ i) (z₁.bv _ (l (k n)))
    have sym (f g) : gap f g=gap g f := congrArg total (funext fun _ => abs_sub_comm _ _)
    rw [sym (H s) _,sym (H s) _] at e₁
    exact (r _).trans e₁)

end Trace

end

/-! ## Compactness of the two actual coordinates on a single subsequence -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}

def box (c M T : ℝ) := height T M (limitSize c M)
structure Limit (z₁ : Cohort ps c) (τ μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) : Prop where
  clocks : Clocks ps τ μ
  fst : Trace (limitSize c M) (box c M T) (z₁.X first) Y₁
  snd : Trace (limitSize c M) (box c M T) (z₁.X second) Y₂

namespace Limit
variable (w : Limit z₁ τ μ Y₁ Y₂)
include w
theorem sub {j : ℕ → ℕ} (l : Tendsto j atTop atTop) :
    Limit (z₁.sub l) τ μ Y₁ Y₂ :=
  ⟨w.clocks.subsequence l,w.fst.sub l,w.snd.sub l⟩

theorem pos (i : s∈unitSeg) : 0<μ s :=
  (z₁.base 0).pos.trans_le (ge_of_tendsto' (w.clocks.energy.tendsto_at i)
    (fun n => (z₁.base n).low _ ((ps n).within i)))

theorem masses : TendstoUniformlyOn (fun n => (ps n).mass) μ atTop unitSeg :=
  w.clocks.masses z₁.high
end Limit

namespace Cohort
variable (z₁ : Cohort ps c)

theorem slices (l : Projection) (n) (s) (i : s∈unitSeg) :
    BV (limitSize c M) (box c M T) (z₁.X l n s) := by
  have b := (z₁.co l n).bound i
  obtain ⟨_,w,h⟩ := (z₁.co l n).frame _ ((ps n).within i)
  unfold X curve
  unfold curve at b
  rw [h.curve] at b ⊢
  exact ⟨w.loop,b,_,w.major⟩

theorem extract (l : Projection) :
    ∃ j : ℕ → ℕ,StrictMono j ∧ ∃ Y,
      Trace (limitSize c M) (box c M T) (z₁.X l ∘ j) Y := by
  obtain ⟨j,k,_,e⟩ := read_limit (z₁.co l) z₁.little
  exact ⟨j,k,e.lift (fun n => z₁.slices _ _)⟩

theorem compact :
    ∃ j : ℕ → ℕ,∃ k : StrictMono j, ∃ τ μ Y₁ Y₂,Limit (z₁.sub k.tendsto_atTop) τ μ Y₁ Y₂ := by
  obtain ⟨i,a,τ,μ,w⟩ := extraction ps
  obtain ⟨j,r,Y₁,v⟩ := (z₁.sub a.tendsto_atTop).extract first
  obtain ⟨k,d,Y₂,u⟩ := ((z₁.sub a.tendsto_atTop).sub r.tendsto_atTop).extract second
  exact ⟨i ∘ j ∘ k,a.comp (r.comp d),τ,μ,Y₁,Y₂,w.subsequence (r.comp d).tendsto_atTop,
    v.sub d.tendsto_atTop,u⟩
end Cohort

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.increasing_selection
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.BV.localBV
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.BV.variation
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.BV.integrable
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.bv_selection
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.bv_unique
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.bv_prim
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.bv_gap
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Trace.moving
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Reads.lift
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Trace.uniform
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cohort.compact
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Limit.masses
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Limit.pos
