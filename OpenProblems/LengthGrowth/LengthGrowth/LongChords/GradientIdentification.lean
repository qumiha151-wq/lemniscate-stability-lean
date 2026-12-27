import LengthGrowth.LongChords.StressSlices

/-! # Spatial gradient identification on the closed unit interval -/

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

namespace Material
open Evolution Evolution.Sequence
variable {e₁ d₁ : ℕ → ℝ} {F J : ℕ → ℝ → ℝ} {Y : ℝ → ℝ}

theorem extend_limit {g : ℝ → ℝ}
    (a : ContinuousOn g (Icc 0 1)) (b : TendstoUniformlyOn J g atTop (Icc 0 1)) :
    ∃ v,Continuous v ∧ TendstoUniformlyOn J v atTop (Icc 0 1) := by
  let r (x : ℝ) := max 0 (min 1 x)
  have q : Continuous r := continuous_const.max (continuous_const.min continuous_id)
  have s (x) : r x∈Icc 0 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨g ∘ r,a.comp_continuous q s,?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ z
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp b _ z] with n i
  intro x t
  simp only [Function.comp_apply,r,min_eq_right t.2,max_eq_right t.1]
  exact i x t

theorem prim_limit (a : ∀ n,Continuous (J n)) (b : Continuous g)
    (v : TendstoUniformlyOn J g atTop (Icc 0 1)) (i : x∈Icc 0 1) :
    Tendsto (fun n => prim (J n) x) atTop (𝓝 (prim g x)) := by
  apply Metric.tendsto_nhds.mpr
  intro δ p
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp v _ (half_pos p)] with n j
  rw [dist_comm,Real.dist_eq,prim,prim,←intervalIntegral.integral_sub
    (b.intervalIntegrable _ _) ((a n).intervalIntegrable _ _),←Real.norm_eq_abs]
  have h (t) (l : t∈uIoc 0 x) : ‖g t-J n t‖≤δ/2 := by
    rw [uIoc_of_le i.1] at l
    rw [←dist_eq_norm]
    exact (j _ ⟨l.1.le,l.2.trans i.2⟩).le
  apply (intervalIntegral.norm_integral_le_of_norm_le_const h).trans_lt
  rw [sub_zero,abs_of_nonneg i.1]
  exact (mul_le_of_le_one_right (half_pos p).le i.2).trans_lt (half_lt_self p)

end Material

end Recovery

end

/-! ## Uniqueness on the closed parameter interval -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}

namespace Material
open Evolution Evolution.Sequence
variable {e₁ d₁ : ℕ → ℝ} {F J : ℕ → ℝ → ℝ} {Y : ℝ → ℝ}

namespace Samples
variable (u₁ : Samples e₁ d₁ C D F J)
include u₁

variable (c₁ : ∀ x∈Icc 0 1,Tendsto (fun n => F n x) atTop (𝓝 (Y x)))
include c₁

theorem identify (b : Continuous g) (v : TendstoUniformlyOn J g atTop (Icc 0 1))
    (i : x∈Icc 0 1) : derivWithin Y (Icc 0 1) x=g x := by
  have u (t) (l : t∈Icc 0 1) : Y t=prim g t+Y 0 := by
    have q := tendsto_nhds_unique (u₁.primitive c₁ l)
      (prim_limit (fun n => (u₁.cont n).1) b v l)
    exact sub_eq_iff_eq_add.mp q
  have a := ((prime b x).add_const (Y 0)).hasDerivWithinAt (s:=Icc (0:ℝ) 1)
  exact (a.congr u (u _ i)).derivWithin (uniqueDiffOn_Icc_zero_one x i)

theorem convergence :
    TendstoUniformlyOn J (derivWithin Y (Icc 0 1)) atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ z
  by_contra h
  simp only [eventually_atTop,not_exists,not_forall,not_lt] at h
  choose j a t i u using h
  have v : Tendsto j atTop atTop := tendsto_atTop_mono a tendsto_id
  obtain ⟨k,e,f,b,l⟩ := (u₁.reindex v).extract
  obtain ⟨g,r,m⟩ := extend_limit b l
  have g₁ {x : ℝ} := ((u₁.reindex v).reindex e.tendsto_atTop).identify
    (x:=x) (Y:=Y) (fun x s => ((c₁ x s).comp v).comp e.tendsto_atTop) r m
  obtain ⟨n,p⟩ := (Metric.tendstoUniformlyOn_iff.mp m _ z).exists
  have d := u (k n)
  rw [g₁ (i (k n))] at d
  exact (p _ (i (k n))).not_ge d

end Samples
end Material

end Recovery

end

/-! ## The derivative and all primitive identities on a good slice -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}

namespace Material
open Evolution Evolution.Sequence
variable {e₁ d₁ : ℕ → ℝ} {F J : ℕ → ℝ → ℝ} {Y : ℝ → ℝ}

namespace Samples
variable (u₁ : Samples e₁ d₁ C D F J)
include u₁

variable (c₁ : ∀ x∈Icc 0 1,Tendsto (fun n => F n x) atTop (𝓝 (Y x)))
include c₁

theorem profile :
    ContinuousOn (derivWithin Y (Icc 0 1)) (Icc 0 1) ∧
    (∀ x∈Icc 0 1,HasDerivWithinAt Y (derivWithin Y (Icc 0 1) x) (Icc 0 1) x) ∧
    ∀ x∈Icc 0 1,prim (derivWithin Y (Icc 0 1)) x=Y x-Y 0 := by
  have m := u₁.convergence c₁
  have r := m.continuousOn (Eventually.of_forall (fun n => (u₁.cont n).1.continuousOn)).frequently
  obtain ⟨g,a,b⟩ := extend_limit r m
  have v (x) (i : x∈Icc 0 1) : Y x=prim g x+Y 0 :=
    sub_eq_iff_eq_add.mp (tendsto_nhds_unique (u₁.primitive c₁ i)
      (prim_limit (fun n => (u₁.cont n).1) a b i))
  refine ⟨r,fun x i => ?_,fun x i => ?_⟩
  · rw [u₁.identify c₁ a b i]
    exact ((prime a x).add_const (Y 0)).hasDerivWithinAt.congr v (v x i)
  · have k : EqOn (derivWithin Y (Icc 0 1)) g (uIcc 0 x) := by
      rw [uIcc_of_le i.1]
      exact fun _ l => u₁.identify c₁ a b ⟨l.1,l.2.trans i.2⟩
    rw [prim, intervalIntegral.integral_congr k,←prim,v x i,add_sub_cancel_right]

end Samples
end Material

end Recovery

end

/-! ## Recovering the spatial derivative at moving clock times -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}
open Phase.Transport
variable {k₁ : ℕ → ℝ} {τ m₁ U : ℝ → ℝ} {Δ : ℝ} {j : ℕ → ℕ}
variable {ps : ∀ n,Flow T (k₁ n) M}
variable {K₀ : ℝ} {F U J : ℕ → ℝ → ℝ → ℝ}
  (hi : Tendsto k₁ atTop atTop)
  (co : ∀ n,Coordinate (ps n) c K₀ (F n) (U n) (J n))
  (enough : Frenet.price c K₀≤C)
include hi co enough


variable {r₁ : ℕ → ℝ} {X₀ : ℝ → ℝ → ℝ}
  (i₁ : ∀ n,r₁ n∈Icc 0 1) (loss : ∀ n,(ps n).loss ((ps n).phys (r₁ n))≤D)
include i₁ loss

theorem bounded_samples :
    Samples (fun n => scale (k₁ n))
      (fun n => C*((ps n).loss ((ps n).phys (r₁ n))+(scale (k₁ n))^2))
      C (C*(D+1)) (fun n => curve (ps n) (F n) (r₁ n))
      (fun n => curve (ps n) (J n) (r₁ n)) := by
  have a := zero_lt_one.trans_le ((le_max_left 1 _).trans enough)
  refine ⟨?_,fun n => (co n).small,?_,?_⟩
  · simpa only [scale,one_div,Pi.inv_def,Function.comp_def] using
      ((tendsto_pow_atTop (by decide : 2≠0)).comp hi).inv_tendsto_atTop
  · intro n
    have p : 0≤scale (k₁ n) := by unfold scale;positivity
    refine mul_le_mul_of_nonneg_left (add_le_add (loss n) ?_) a.le
    exact pow_le_one₀ p ((co n).small.trans (by norm_num))
  · intro n h w
    obtain ⟨f,r,_,t,_⟩ := (co n).data (i₁ n) w enough
    exact ⟨f,r,t⟩

theorem at_moving_times (conv : Converge ps F C X₀) (i : s∈Icc 0 1)
    (v : Tendsto r₁ atTop (𝓝 s)) :
    TendstoUniformlyOn (fun n => curve (ps n) (J n) (r₁ n))
      (derivWithin (X₀ s) (Icc 0 1)) atTop (Icc 0 1) := by
  apply (bounded_samples hi co enough i₁ loss).convergence
  intro x l
  have e : x∈Icc (0:ℝ) 3 := Icc_subset_Icc le_rfl (by norm_num) l
  exact conv.2.1.tendsto_comp (conv.1 _ ⟨i,e⟩)
    (tendsto_nhdsWithin_iff.mpr ⟨v.prodMk_nhds tendsto_const_nhds,
      Eventually.of_forall (fun n => ⟨i₁ n,e⟩)⟩)

end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.prim_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Samples.identify
#print axioms LengthGrowth.LongChords.Recovery.Material.Samples.convergence
#print axioms LengthGrowth.LongChords.Recovery.Material.Samples.profile
#print axioms LengthGrowth.LongChords.Recovery.Material.bounded_samples
#print axioms LengthGrowth.LongChords.Recovery.Material.at_moving_times
