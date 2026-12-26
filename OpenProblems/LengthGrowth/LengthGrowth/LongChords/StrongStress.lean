import LengthGrowth.LongChords.LaterSlice

/-! # Interval tests and strong convergence of the normalized stress variable -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Evolution
variable {F U : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {I : Set ℝ}
namespace IntervalTests
open Phase.Time
abbrev L := Space 1
variable {W : ℕ → L} {w : L}

def observed (W : ℕ → L) (w : L) : Submodule ℝ L where
  carrier := {y | Tendsto (fun n => inner ℝ y (W n)) atTop (𝓝 (inner ℝ y w))}
  add_mem' := by
    intro x y i j
    simp only [mem_ofPred_eq,inner_add_left] at *
    exact i.add j
  zero_mem' := by simp
  smul_mem' := by
    intro c x i
    simp only [mem_ofPred_eq,real_inner_smul_left] at *
    exact i.const_mul _

def flag (x : ℝ) : L := indicatorConstLp 2 (measurableSet_Ioc (a:=0) (b:=x))
  (measure_ne_top (volume.restrict (Ioc 0 (1:ℝ))) _) 1

theorem flag_inner (i : x∈Icc 0 1) (y : L) :
    inner ℝ (flag x) y=∫ s in 0..x,y s := by
  rw [flag,L2.inner_indicatorConstLp_one,intervalIntegral.integral_of_le i.1,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right i.2)]

theorem dense (m : ∀ x∈Icc 0 1,Tendsto (fun n => ∫ s in 0..x,W n s)
    atTop (𝓝 (∫ s in 0..x,w s))) :
    (observed W w).topologicalClosure=⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff,Submodule.eq_bot_iff]
  intro v k
  apply Lp.ext
  apply EventuallyEq.trans _ (Lp.coeFn_zero _ _ _).symm
  have p : ⇑v =ᵐ[volume.restrict (Ioc 0 1)] deriv (fun _ => (0:ℝ)) := by
    apply identify zero_lt_one
    intro x i
    have h : flag x∈observed W w := by
      change Tendsto _ _ _
      simp only [flag_inner i]
      exact m x i
    rw [←flag_inner i,sub_zero]
    exact (Submodule.mem_orthogonal _ _).mp k _ h
  simpa only [deriv_const',Pi.zero_def] using p

end IntervalTests
end Evolution
end Recovery

end

/-! ## From convergence on subintervals and a one-sided bound to strong convergence -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Evolution
variable {F U : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {I : Set ℝ}
namespace IntervalTests
open Phase.Time
variable {W : ℕ → L} {w : L}

theorem strong (m : ∀ x∈Icc 0 1,Tendsto (fun n => ∫ s in 0..x,W n s)
    atTop (𝓝 (∫ s in 0..x,w s)))
    (u : ∀ d : ℝ,0<d → ∀ᶠ n in atTop,‖W n‖^2<‖w‖^2+d) :
    Tendsto W atTop (𝓝 w) := by
  have h : w∈closure (↑(observed W w) : Set L) := by
    rw [←Submodule.topologicalClosure_coe,dense m]
    exact Submodule.mem_top
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨v,i,j⟩ := Metric.mem_closure_iff.mp h (ε/4) (by positivity)
  have r : Tendsto (fun n => inner ℝ v (W n)) atTop (𝓝 (inner ℝ v w)) := i
  have k : 0<ε^2/32 := by positivity
  filter_upwards [u _ k,r.eventually (lt_mem_nhds (sub_lt_self _ k))] with n a b
  have z : ‖w-v‖^2<(ε/4)^2 := by
    rw [←dist_eq_norm]
    exact pow_lt_pow_left₀ j dist_nonneg (by decide)
  have l : dist (W n) v<ε/2 := by
    rw [dist_eq_norm]
    rw [norm_sub_sq_real,real_inner_comm] at z
    have y := norm_sub_sq_real (W n) v
    rw [real_inner_comm] at y
    nlinarith only [a,b,z,y,e,norm_nonneg (W n-v)]
  exact (dist_triangle_right (W n) w v).trans_lt (by linarith only [l,j,e])

theorem norm_sq (i : Phase.Sq 1 f) : ‖embed 1 f‖^2=sq f := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def,sq,total,intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [coe_embed i] with x a
  rw [a,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem integral_embed (i : Phase.Sq 1 f) (j : x∈Icc 0 1) :
    (∫ s in 0..x,embed 1 f s)=prim f x := by
  rw [prim,intervalIntegral.integral_of_le j.1,intervalIntegral.integral_of_le j.1]
  apply integral_congr_ae
  exact (coe_embed i).filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right j.2) le_rfl))

theorem strong_sq {R : ℕ → ℝ → ℝ} (h : Phase.Sq 1 f)
    (k : ∀ᶠ n in atTop,Phase.Sq 1 (R n))
    (m : ∀ x∈Icc 0 1,Tendsto (fun n => prim (R n) x) atTop (𝓝 (prim f x)))
    (u : ∀ d : ℝ,0<d → ∀ᶠ n in atTop,sq (R n)<sq f+d) :
    Tendsto (fun n => gap 1 (R n) f) atTop (𝓝 0) := by
  have r : Tendsto (fun n => embed 1 (R n)) atTop (𝓝 (embed 1 f)) := by
    apply strong
    · intro x i
      rw [integral_embed h i]
      apply (m x i).congr'
      filter_upwards [k] with n j
      exact (integral_embed j i).symm
    intro d e
    filter_upwards [u d e,k] with n l i
    rwa [norm_sq h,norm_sq i]
  have c := (r.dist (tendsto_const_nhds (x:=embed 1 f))).pow 2
  rw [dist_self,zero_pow (by decide : (2:ℕ)≠0)] at c
  apply c.congr'
  filter_upwards [k] with n i
  exact metric_gap zero_lt_one i h

end IntervalTests
end Evolution
end Recovery

end

/-! ## Strong stress recovery along arbitrary sequences of interior times -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Evolution
variable {F U : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {I : Set ℝ}
namespace Sequence
variable {e : ℕ → ℝ} {E D : ℕ → ℝ → ℝ} {m₁ : ℝ → ℝ}
variable {F U V : ℕ → ℝ → ℝ → ℝ} {p : ℕ → ℝ}
variable {J : ℕ → ℝ → ℝ → ℝ} {L : ℝ}
variable (z₁ : Limit a b C e E D m₁ F U J)
include z₁

theorem Limit.squares (i : s∈Ioo a b) (j : Tendsto p atTop (𝓝 s)) :
    ∀ᶠ n in atTop,Phase.Sq 1 (J n (p n)) := by
  filter_upwards [j.eventually (Icc_mem_nhds i.1 i.2),
    z₁.high.eventually (gt_mem_nhds zero_lt_one)] with n u v
  obtain ⟨y,_,_,w,_⟩ := (z₁.slab n).slice _ u 1 (right_mem_Icc.mpr v.le)
  rw [w]
  exact .of_cont y.dV.continuous.continuousOn

theorem Limit.primitive (i : s∈Ioo a b) (j : Tendsto p atTop (𝓝 s))
    (h : ∀ x∈Icc 0 1,Tendsto (fun n => F n (p n) x) atTop (𝓝 (f x))) (l : x∈Icc 0 1) :
    Tendsto (fun n => prim (J n (p n)) x) atTop (𝓝 (f x-f 0)) := by
  have u := (h x l).sub (h 0 (left_mem_Icc.mpr zero_le_one))
  have w := z₁.toRegime.small i j
  have v : Tendsto (fun n => 2*e n*C+√(2*C^2*(e n^2*(D n (p n)+e n^2))))
      atTop (𝓝 0) := by
    simpa using (((z₁.high.const_mul 2).mul_const C).add ((w.const_mul (2*C^2)).sqrt))
  apply (tendsto_iff_dist_tendsto_zero).mpr
  have r := tendsto_iff_dist_tendsto_zero.mp u
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (by
    simpa only [add_zero] using v.add r)
  filter_upwards [j.eventually (Icc_mem_nhds i.1 i.2),
    z₁.high.eventually (gt_mem_nhds zero_lt_one)] with n y k
  obtain ⟨b,b₁,_,b₂,_⟩ := (z₁.slab n).slice _ y 1 (right_mem_Icc.mpr k.le)
  apply le_trans (dist_triangle _ (F n (p n) x-F n (p n) 0) _)
  apply add_le_add_left
  rw [dist_comm,Real.dist_eq,b₁,b₂]
  have q := primitive_error b l
  rw [show 2*C^2*(e n^2*(D n (p n)+e n^2))=e n^2*(2*C*(C*(D n (p n)+e n^2))) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (z₁.cost n).ep.le]
  exact q

theorem Limit.strong (i : s∈Ioo a b) (j : Tendsto p atTop (𝓝 s))
    (h : ∀ x∈Icc 0 1,Tendsto (fun n => F n (p n) x) atTop (𝓝 (f x)))
    (z : Phase.Sq 1 g) (k : ∀ x∈Icc 0 1,prim g x=f x-f 0)
    {Q : ℝ → ℝ} (q : ContinuousAt Q s) (v : Q s=sq g)
    (m : ∀ᵐ t,t∈Ioo a b → Comparison F Q t) :
    Tendsto (fun n => Phase.Time.gap 1 (J n (p n)) g) atTop (𝓝 0) := by
  apply IntervalTests.strong_sq z (z₁.squares i j)
  · intro x y
    rw [k x y]
    exact z₁.primitive i j h y
  intro d e
  rw [←v]
  exact z₁.upper i j q m e

end Sequence
end Evolution
end Recovery

end

/-! ## A compactness criterion that also identifies the moving target -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Evolution
variable {F U : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {I : Set ℝ}
namespace Sequence
variable {e : ℕ → ℝ} {E D : ℕ → ℝ → ℝ} {m₁ : ℝ → ℝ}
variable {F U V : ℕ → ℝ → ℝ → ℝ} {p : ℕ → ℝ}

theorem compact_uniform {H : Type*} [MetricSpace H] {f : ℕ → ℝ → H} {g : ℝ → H}
    {K : Set ℝ} (k : IsCompact K)
    (h : ∀ s∈K,∀ p : ℕ → ℝ,Tendsto p atTop (𝓝 s) →
      ∀ n : ℕ → ℕ,Tendsto n atTop atTop → Tendsto (fun j => f (n j) (p j)) atTop (𝓝 (g s))) :
    TendstoUniformlyOn f g atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε e
  by_contra q
  simp only [eventually_atTop,not_exists,not_forall,not_lt] at q
  choose n a t i v using q
  have y (j) : ∃ m : ℕ,j≤m ∧ dist (f m (t j)) (g (t j))<ε/2 := by
    have r := h _ (i j) _ tendsto_const_nhds _ tendsto_id
    exact ((eventually_ge_atTop j).and (Metric.tendsto_nhds.mp r _ (half_pos e))).exists
  choose m b u using y
  obtain ⟨s,l,σ,r,g₁⟩ := k.tendsto_subseq i
  have c := h _ l _ g₁ (n ∘ σ) ((tendsto_atTop_mono a tendsto_id).comp r.tendsto_atTop)
  have d := h _ l _ g₁ (m ∘ σ) ((tendsto_atTop_mono b tendsto_id).comp r.tendsto_atTop)
  have z := d.dist c
  rw [dist_self] at z
  obtain ⟨j,o⟩ := (z.eventually (gt_mem_nhds (half_pos e))).exists
  simp only [Function.comp_apply] at o
  linarith only [v (σ j),u (σ j),o,dist_comm (f (m (σ j)) (t (σ j))) (g (t (σ j))),
    dist_triangle (g (t (σ j))) (f (m (σ j)) (t (σ j))) (f (n (σ j)) (t (σ j)))]

theorem reindex {n : ℕ → ℕ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {K : Set ℝ}
    (k : Tendsto n atTop atTop) (h : TendstoUniformlyOn f g atTop K) :
    TendstoUniformlyOn (f ∘ n) g atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  exact fun r i => k.eventually (h r i)
variable {J : ℕ → ℝ → ℝ → ℝ} {L : ℝ}
variable (z₁ : Limit a b C e E D m₁ F U J)
include z₁

theorem Limit.reindex {n : ℕ → ℕ} (k : Tendsto n atTop atTop) :
    Limit a b C (e ∘ n) (E ∘ n) (D ∘ n) m₁ (F ∘ n) (U ∘ n) (J ∘ n) :=
  ⟨⟨fun i => z₁.cost (n i),z₁.high.comp k,Sequence.reindex k z₁.uniform,z₁.cont⟩,
    fun i => z₁.slab (n i)⟩

end Sequence
end Evolution
end Recovery

end

/-! ## Uniform interior recovery in the spatial L² metric -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Evolution
variable {F U : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {I : Set ℝ}
namespace Sequence
variable {e : ℕ → ℝ} {E D : ℕ → ℝ → ℝ} {m₁ : ℝ → ℝ}
variable {F U V : ℕ → ℝ → ℝ → ℝ} {p : ℕ → ℝ}
variable {X₀ G₀ : ℝ → ℝ → ℝ}
open Phase.Time

structure Profile (a b : ℝ) (F : ℕ → ℝ → ℝ → ℝ) (X₀ G₀ : ℝ → ℝ → ℝ) : Prop where
  vertical : ∀ x∈Icc 0 1,TendstoUniformlyOn (fun n t => F n t x) (fun t => X₀ t x) atTop (Icc a b)
  continuous : ∀ x∈Icc 0 1,ContinuousOn (fun t => X₀ t x) (Icc a b)
  spatial : ∀ t∈Ioo a b,Phase.Sq 1 (G₀ t)
  interval : ∀ t∈Ioo a b,∀ x∈Icc 0 1,prim (G₀ t) x=X₀ t x-X₀ t 0
  moment : ContinuousOn (fun t => sq (G₀ t)) (Ioo a b)
  regular : ∀ᵐ t,t∈Ioo a b → Comparison F (fun t => sq (G₀ t)) t

theorem Profile.reindex (r : Profile a b F X₀ G₀) {n : ℕ → ℕ} (k : Tendsto n atTop atTop) :
    Profile a b (F ∘ n) X₀ G₀ := by
  refine ⟨fun _ i => Sequence.reindex k (r.vertical _ i),r.continuous,r.spatial,
    r.interval,r.moment,?_⟩
  filter_upwards [r.regular] with t l i
  obtain ⟨f,g,h,q⟩ := l i
  exact ⟨f,g,Sequence.reindex k h,q⟩
variable {J : ℕ → ℝ → ℝ → ℝ} {L : ℝ}
variable (z₁ : Limit a b C e E D m₁ F U J)
include z₁

theorem Limit.spatial (r : Profile a b F X₀ G₀)
    (i : s∈Ioo a b) (j : Tendsto p atTop (𝓝 s)) :
    Tendsto (fun n => embed 1 (J n (p n))) atTop (𝓝 (embed 1 (G₀ s))) := by
  have l (x) (k : x∈Icc 0 1) : Tendsto (fun n => F n (p n) x) atTop (𝓝 (X₀ s x)) :=
    (r.vertical x k).tendsto_comp (r.continuous x k s (Ioo_subset_Icc_self i))
      (tendsto_nhdsWithin_iff.mpr ⟨j,j.eventually (Icc_mem_nhds i.1 i.2)⟩)
  have m := z₁.strong i j (f:=X₀ s) l (r.spatial s i) (r.interval s i)
    (r.moment.continuousAt (isOpen_Ioo.mem_nhds i)) rfl r.regular
  apply Metric.tendsto_nhds.mpr
  intro δ d
  filter_upwards [z₁.squares i j,m.eventually (gt_mem_nhds (sq_pos_of_pos d))] with n v u
  rw [←metric_gap zero_lt_one v (r.spatial _ i)] at u
  nlinarith only [u,d,dist_nonneg (x:=embed 1 (J n (p n))) (y:=embed 1 (G₀ s))]

theorem Limit.uniform_gap (r : Profile a b F X₀ G₀) {K : Set ℝ}
    (u : IsCompact K) (k : K ⊆ Ioo a b) :
    TendstoUniformlyOn (fun n t => gap 1 (J n t) (G₀ t)) (fun _ => 0) atTop K := by
  have h : TendstoUniformlyOn (fun n t => embed 1 (J n t)) (fun t => embed 1 (G₀ t))
      atTop K := compact_uniform u fun _ i _ l _ v =>
    (z₁.reindex v).spatial (r.reindex v) (k i) l
  rw [Metric.tendstoUniformlyOn_iff] at *
  intro δ o
  filter_upwards [h _ (Real.sqrt_pos.mpr o),z₁.high.eventually (gt_mem_nhds zero_lt_one)]
    with n x l
  intro t y
  obtain ⟨w,_,_,v,_⟩ := (z₁.slab n).slice t (Ioo_subset_Icc_self (k y)) 1 (right_mem_Icc.mpr l.le)
  have b : Phase.Sq 1 (J n t) := by rw [v];exact .of_cont w.dV.continuous.continuousOn
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (gap_pos zero_lt_one _ _),
    ←metric_gap zero_lt_one b (r.spatial _ (k y)),dist_comm]
  exact (pow_lt_pow_left₀ (x t y) dist_nonneg (by decide : (2:ℕ)≠0)).trans_eq (Real.sq_sqrt o.le)

end Sequence
end Evolution
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Evolution.IntervalTests.dense
#print axioms LengthGrowth.LongChords.Recovery.Evolution.IntervalTests.strong_sq
#print axioms LengthGrowth.LongChords.Recovery.Evolution.Sequence.Limit.strong
#print axioms LengthGrowth.LongChords.Recovery.Evolution.Sequence.compact_uniform
#print axioms LengthGrowth.LongChords.Recovery.Evolution.Sequence.Limit.reindex
#print axioms LengthGrowth.LongChords.Recovery.Evolution.Sequence.Limit.spatial
#print axioms LengthGrowth.LongChords.Recovery.Evolution.Sequence.Limit.uniform_gap
