import LengthGrowth.LongChords.LengthFromStress

/-! # Spatial L² traces under a moving phase lift -/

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
namespace Phase
namespace Pullback
open Time
variable {P a b C c d x y s t m n β : ℝ} {G : Set ℝ}
variable {N D M U f g p q : ℝ → ℝ}

variable {H : Type*} [MetricSpace H] [CompleteSpace H]

theorem extension (w : Clock a b G D N) (F : ℝ → H)
    (r : ∀ s∈Icc a b,∀ ε : ℝ,0<ε → ∃ A∈𝓝 s,∃ u : H,∀ t∈A,t∈G → dist (F t) u<ε) :
    ∃ L : ℝ → H,ContinuousOn L (Icc a b) ∧ EqOn L F G := by
  have : Nonempty H := ⟨F a⟩
  let L (s : ℝ) := (𝓝[G] s).limUnder F
  have y (s) (i : s∈Icc a b) : Tendsto F (𝓝[G] s) (𝓝 (L s)) := by
    have := w.fills i
    apply tendsto_nhds_limUnder
    rw [←cauchy_map_iff_exists_tendsto,Metric.cauchy_iff]
    refine ⟨inferInstance,?_⟩
    intro ε e
    obtain ⟨A,l,u,v⟩ := r s i _ (half_pos e)
    have m : A ∩ G∈𝓝[G] s := inter_mem (mem_nhdsWithin_of_mem_nhds l) self_mem_nhdsWithin
    refine ⟨_,image_mem_map m,?_⟩
    rintro _ ⟨x,⟨x₁,x₂⟩,rfl⟩ _ ⟨z,⟨z₁,z₂⟩,rfl⟩
    exact (dist_triangle_right _ _ u).trans_lt (by
      simpa only [add_halves] using add_lt_add (v x x₁ x₂) (v z z₁ z₂))
  have k (s) (i : s∈Icc a b) (A : Set ℝ) (l : A∈𝓝 s) (u : H) (ε : ℝ)
      (v : ∀ t∈A,t∈G → dist (F t) u<ε) : dist (L s) u≤ε := by
    have := w.fills i
    apply le_of_tendsto ((y s i).dist tendsto_const_nhds)
    filter_upwards [mem_nhdsWithin_of_mem_nhds l,self_mem_nhdsWithin] with t h j
    exact (v t h j).le
  refine ⟨L,?_,?_⟩
  · intro s i
    apply Metric.tendsto_nhds.mpr
    intro ε e
    obtain ⟨A,l,u,v⟩ := r s i (ε/3) (by positivity)
    have n := k s i A l u _ v
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.mpr l),
      self_mem_nhdsWithin] with t h j
    exact (dist_triangle_right _ _ u).trans_lt (by linarith only [k t j A h u _ v,n,e])
  · intro s i
    apply dist_le_zero.mp
    apply le_of_forall_pos_lt_add
    intro ε e
    have j := Ioo_subset_Icc_self (w.good i)
    obtain ⟨A,l,u,v⟩ := r s j (ε/3) (by positivity)
    exact (dist_triangle_right _ _ u).trans_lt (by
      linarith only [k s j A l u _ v,v s (mem_of_mem_nhds l) i,e])

end Pullback
end Phase

end

/-! ## The Jacobian of the phase lift and its action on L² -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
namespace Pullback
open Time
variable {P a b C c d x y s t m n β : ℝ} {G : Set ℝ}
variable {N D M U f g p q : ℝ → ℝ}

structure Lift (P c : ℝ) (A J : ℝ → ℝ) : Prop where
  period : 0<P
  lower : 0<c
  cont : Continuous J
  bound : ∀ s,c≤J s
  eqn : ∀ x, HasDerivAt A (J x) x
  shift : ∀ x,A (x+1)=A x+P

variable {A J : ℝ → ℝ} (w : Lift P c A J)
include w

theorem Lift.continuous : Continuous A :=
  continuous_iff_continuousAt.mpr fun x => (w.eqn x).continuousAt

theorem Lift.integral (i : Continuous f) (j : Function.Periodic f P) :
    (∫ x in 0..1,f (A x)*J x)=∫ x in 0..P,f x := by
  have h := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=1)
    (fun x _ => w.eqn x) w.cont.continuousOn i
  rw [show A 1=A 0+P by simpa using w.shift 0,j.intervalIntegral_add_eq _ 0,zero_add] at h
  exact h

theorem Lift.transfer (u : Continuous f) (v : Continuous g)
    (e : Function.Periodic f P) (l : Function.Periodic g P) :
    c*gap 1 (f ∘ A) (g ∘ A)≤gap P f g := by
  have k : Continuous (fun x => (f x-g x)^2) := (u.sub v).pow 2
  have t : Function.Periodic (fun x => (f x-g x)^2) P := by
    intro x
    dsimp only
    rw [e x,l x]
  have b : Continuous (fun x => (f (A x)-g (A x))^2) := k.comp w.continuous
  unfold gap normSq
  rw [←w.integral k t,←intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on zero_le_one
    ((continuous_const.mul b).intervalIntegrable _ _) ((b.mul w.cont).intervalIntegrable _ _)
    (fun x _ => by
      simp only [Function.comp_apply]
      rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left (w.bound x) (sq_nonneg _))

theorem Lift.dist_sq (u : Continuous f) (v : Continuous g)
    (e : Function.Periodic f P) (l : Function.Periodic g P) :
    c*dist (embed 1 (f ∘ A)) (embed 1 (g ∘ A))^2≤dist (embed P f) (embed P g)^2 := by
  rw [metric_gap zero_lt_one (.of_cont (u.comp w.continuous).continuousOn)
    (.of_cont (v.comp w.continuous).continuousOn),
    metric_gap w.period (.of_cont u.continuousOn) (.of_cont v.continuousOn)]
  exact w.transfer u v e l

end Pullback
end Phase

end

/-! ## Continuity after composition with a fixed continuous profile -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
namespace Pullback
open Time
variable {P a b C c d x y s t m n β : ℝ} {G : Set ℝ}
variable {N D M U f g p q : ℝ → ℝ}
variable {A J V W X Y : ℝ → ℝ → ℝ}

def Joint (a b : ℝ) (A : ℝ → ℝ → ℝ) :=
  ContinuousOn (Function.uncurry A) (Icc a b ×ˢ Icc 0 1)

theorem Joint.slice (j : Joint a b A) (s) (i : s∈Icc a b) :
    ContinuousOn (A s) (uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one]
  exact (show ContinuousOn (Function.uncurry A) _ from j).comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ k => ⟨i,k⟩)

theorem Joint.spatial (j : Joint a b A) : ContinuousOn (fun t => embed 1 (A t)) (Icc a b) := by
  have k := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (show ContinuousOn (Function.uncurry A) _ from j)
  apply Metric.continuousOn_iff.mpr
  intro s i ε e
  obtain ⟨δ,h,v⟩ := Metric.uniformContinuousOn_iff.mp k _ (half_pos e)
  refine ⟨δ,h,?_⟩
  intro t l m
  have x := j.slice _ l
  have y := j.slice _ i
  have p : dist (embed 1 (A t)) (embed 1 (A s))^2≤(ε/2)^2 := by
    rw [metric_gap zero_lt_one (.of_cont x) (.of_cont y)]
    have c : ContinuousOn (fun z => (A t z-A s z)^2) (uIcc 0 1) := (x.sub y).pow 2
    have n := intervalIntegral.integral_mono_on zero_le_one
      (c.intervalIntegrable (μ:=volume)) (intervalIntegrable_const (c:=(ε/2)^2)) (by
        intro z r
        have a₁ := v (t,z) ⟨l,r⟩ (s,z) ⟨i,r⟩ (by
          simpa only [Prod.dist_eq,dist_self,max_lt_iff] using And.intro m h)
        rw [Function.uncurry_apply_pair,Function.uncurry_apply_pair,Real.dist_eq] at a₁
        have b := pow_le_pow_left₀ (abs_nonneg _) a₁.le 2
        rwa [sq_abs] at b)
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul,gap,normSq] using n
  nlinarith only [p,e,dist_nonneg (x:=embed 1 (A t)) (y:=embed 1 (A s))]

theorem Joint.fixed (j : Joint a b A) (k : Continuous f) :
    ContinuousOn (fun t => embed 1 (f ∘ A t)) (Icc a b) := by
  apply Joint.spatial
  exact k.comp_continuousOn j

end Pullback
end Phase

end

/-! ## Transfer of spatial L² continuity through the time-dependent lift -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
namespace Pullback
open Time
variable {P a b C c d x y s t m n β : ℝ} {G : Set ℝ}
variable {N D M U f g p q : ℝ → ℝ}
variable {A J V W X Y : ℝ → ℝ → ℝ}

def Strong (P a b : ℝ) (G : Set ℝ) (V : ℝ → ℝ → ℝ) :=
  ∃ L : ℝ → Space P,ContinuousOn L (Icc a b) ∧ EqOn L (fun t => embed P (V t)) G

structure Chart (P c a b : ℝ) (G : Set ℝ) (A J : ℝ → ℝ → ℝ) : Prop where
  lower : 0<c
  joint : Joint a b A
  change : ∀ s∈G,Lift P c (A s) (J s)

structure Spatial (P : ℝ) (G : Set ℝ) (V : ℝ → ℝ → ℝ) : Prop where
  cont : ∀ s∈G,Continuous (V s)
  loop : ∀ s∈G,Function.Periodic (V s) P

theorem Chart.compose (h : Chart P c a b G A J) (w : Clock a b G D N)
    (p : Spatial P G V) (q : Strong P a b G V) :
    Strong 1 a b G (fun s => V s ∘ A s) := by
  obtain ⟨L,y,k⟩ := q
  apply extension w
  intro s i ε e
  have n := h.lower
  let δ := √c*(ε/4)
  have d : 0<δ := by unfold δ;positivity
  have r : ∀ᶠ t in 𝓝[G] s,dist (L t) (L s)<δ :=
    (Metric.tendsto_nhds.mp ((y s i).mono (w.good.trans Ioo_subset_Icc_self)) _ d)
  have := w.fills i
  obtain ⟨x,j,l⟩ := (eventually_mem_nhdsWithin.and r).exists
  let F (t) := embed 1 (V x ∘ A t)
  have z : ContinuousOn F (Icc a b) := h.joint.fixed (p.cont _ j)
  have o : ∀ᶠ t in 𝓝[G] s,dist (F t) (F s)<ε/2 :=
    Metric.tendsto_nhds.mp ((z s i).mono (w.good.trans Ioo_subset_Icc_self)) _ (half_pos e)
  obtain ⟨B,m,g⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (r.and o)
  refine ⟨B,m,F s,?_⟩
  intro t u v
  obtain ⟨v₁,v₂⟩ := g (show t∈B ∩ G from ⟨u,v⟩)
  have b : dist (L t) (L x)<2*δ :=
    (dist_triangle_right _ _ (L s)).trans_lt (by linarith only [v₁,l])
  have a₁ := (h.change _ v).dist_sq (p.cont _ v) (p.cont _ j) (p.loop _ v) (p.loop _ j)
  have b₂ := pow_lt_pow_left₀ b dist_nonneg (by decide : (2:ℕ)≠0)
  rw [k v,k j] at b₂
  have a₂ := a₁.trans_lt b₂
  rw [show (2*δ)^2=c*(ε/2)^2 by
    unfold δ
    rw [mul_pow,mul_pow,Real.sq_sqrt n.le]
    ring] at a₂
  have a₃ := lt_of_mul_lt_mul_left a₂ n.le
  apply (dist_triangle _ (F t) _).trans_lt
  have a₄ : dist (embed 1 (V t ∘ A t)) (F t)<ε/2 := by
    unfold F
    nlinarith only [a₃,e,dist_nonneg (x:=embed 1 (V t ∘ A t)) (y:=embed 1 (V x ∘ A t))]
  exact (add_lt_add a₄ v₂).trans_eq (add_halves _)

end Pullback
end Phase

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Phase.Pullback.extension
#print axioms LengthGrowth.LongChords.Phase.Pullback.Lift.dist_sq
#print axioms LengthGrowth.LongChords.Phase.Pullback.Lift.integral
#print axioms LengthGrowth.LongChords.Phase.Pullback.Joint.fixed
#print axioms LengthGrowth.LongChords.Phase.Pullback.Chart.compose
