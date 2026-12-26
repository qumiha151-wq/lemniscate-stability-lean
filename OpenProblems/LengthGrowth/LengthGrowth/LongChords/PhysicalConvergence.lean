import LengthGrowth.LongChords.ClockSubsequence

/-! # The physical limits of energy, dissipation and position -/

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
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}
open Phase.Transport
variable {k₁ : ℕ → ℝ} {τ m₁ U : ℝ → ℝ} {Δ : ℝ} {j : ℕ → ℕ}
variable {ps : ∀ n,Flow T (k₁ n) M}

namespace Clocks
variable (cl : Clocks ps τ m₁)
include cl

theorem law : ∀ᵐ t,t∈Ioo 0 1 → HasDerivAt m₁ (deriv τ t-(T+m₁ 0-m₁ 1)) t := by
  filter_upwards [cl.scale.ac.ae_differentiableAt] with t d
  intro i
  have j : t∈uIcc 0 1 := Icc_subset_uIcc (Ioo_subset_Icc_self i)
  have k := (((d j).hasDerivAt.const_add (m₁ 0)).fun_sub
    ((hasDerivAt_id' t).const_mul (T+m₁ 0-m₁ 1)))
  rw [mul_one] at k
  apply k.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds i.1 i.2] with x h
  exact cl.affine h

theorem param : Parametrization T τ (fun n => (ps n).phys) (fun n => (ps n).time) :=
  ⟨cl.physical,fun n _ i => (ps n).range (Ioo_subset_Icc_self i),
    fun n _ i => (ps n).left (Ioo_subset_Icc_self i)⟩
variable {W₁ : ℝ → ℝ}
  (cont : ContinuousOn W₁ (Ioo 0 T))
  (match₁ : ∀ᵐ t,t∈Ioo 0 1 → 0<deriv τ t → τ t∈Ioo 0 T → W₁ (τ t)=m₁ t)

include cont match₁

theorem link : Link T (T+m₁ 0-m₁ 1) τ m₁ W₁ :=
  ⟨cl.scale,cl.scale.span.trans_le cl.span_low,cl.ac,cl.law,cont,match₁⟩

theorem transfer (i : 0<a) (j : b<T) :
    TendstoUniformlyOn (fun n => (ps n).time) (inverse (m₁ 0) (T+m₁ 0-m₁ 1) W₁) atTop (Icc a b) ∧
    TendstoUniformlyOn (fun n => (ps n).energy) W₁ atTop (Icc a b) :=
  (cl.link cont match₁).uniform cl.param i j cl.energy (fun n t u => by
    rw [Flow.clockEnergy,(ps n).left (Ioo_subset_Icc_self u)])

end Clocks
end Material
end Recovery

end

/-! ## Dissipation measures and the inputs of the length argument for actual flows -/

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

namespace Clocks
variable (cl : Clocks ps τ m₁)
include cl
variable {W₁ : ℝ → ℝ}
  (cont : ContinuousOn W₁ (Ioo 0 T))
  (match₁ : ∀ᵐ t,t∈Ioo 0 1 → 0<deriv τ t → τ t∈Ioo 0 T → W₁ (τ t)=m₁ t)

include cont match₁

theorem regime (i : 0<a) (l : b<T) (k : Tendsto k₁ atTop atTop)
    (v : 1≤C) (q : 152*M^2≤C) :
    Regime a b C (fun n => Material.scale (k₁ n)) (fun n => (ps n).energy)
      (fun n => (ps n).loss) W₁ := by
  refine ⟨fun n => actual_cost (ps n).flow i (ps n).zoom v q
    (fun _ h => (ps n).envelope _ (Icc_subset_Icc i.le l.le h)),?_,
    (cl.transfer cont match₁ i l).2,cont.mono (Icc_subset_Ioo i l)⟩
  simpa only [Material.scale,one_div,Pi.inv_def,Function.comp_def] using
    ((tendsto_pow_atTop (by decide : 2≠0)).comp k).inv_tendsto_atTop

theorem dissipation {P β : ℝ} (i : a∈Ioo 0 T) (l : b∈Ioo 0 T) (h : a≤b)
    (d : 0<β) (z : Phase.Time.Energy P β a b W₁)
    (q : ContinuousOn f (Icc a b)) :
    Tendsto (fun n => ∫ t in a..b,f t*((ps n).shape.dissipation t/k₁ n^3)) atTop
      (𝓝 (∫ t in a..b,f t*(-deriv W₁ t))) := by
  have u : Tendsto (fun n => Phase.Transport.loss a b (ps n).energy f) atTop
      (𝓝 (Phase.Transport.loss a b W₁ f)) :=
    ((cl.link cont match₁).physical_convergence (E:=fun n => (ps n).energy) cl.param i l h
      cl.energy (fun n t r => by rw [Flow.clockEnergy,(ps n).left (Ioo_subset_Icc_self r)])
      d z (fun n => falling (ps n).flow i.1 h (ps n).zoom)).2.2.2.2 f q
  exact u.congr' (Eventually.of_forall fun n => physical_loss (ps n).flow i.1 h (k₁ n) f)

end Clocks
end Material
end Recovery

end

/-! ## Uniform convergence of positions on physical space-time rectangles -/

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

namespace Clocks
variable (cl : Clocks ps τ m₁)
include cl
variable {W₁ : ℝ → ℝ}
  (cont : ContinuousOn W₁ (Ioo 0 T))
  (match₁ : ∀ᵐ t,t∈Ioo 0 1 → 0<deriv τ t → τ t∈Ioo 0 T → W₁ (τ t)=m₁ t)

variable {F : ℕ → ℝ → ℝ → ℝ} {Y X : ℝ → ℝ → ℝ}
  (i : 0<a) (endTime : b<T)
  (cy : ContinuousOn (Function.uncurry Y) (Icc 0 1 ×ˢ Icc 0 3))
  (match₂ : ∀ t∈Ioo 0 T,∀ x∈Icc 0 3,
    X t x=Y (inverse (m₁ 0) (T+m₁ 0-m₁ 1) W₁ t) x)
  (pos : TendstoUniformlyOn (fun n z => F n ((ps n).phys z.1) z.2)
    (Function.uncurry Y) atTop (Icc 0 1 ×ˢ Icc 0 3))
include cont match₁ i endTime cy match₂ pos

theorem positions : TendstoUniformlyOn (fun n => Function.uncurry (F n)) (Function.uncurry X)
    atTop (Icc a b ×ˢ Icc 0 3) := by
  let H := inverse (m₁ 0) (T+m₁ 0-m₁ 1) W₁
  have u := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous cy
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε e
  obtain ⟨δ,r,h⟩ := Metric.uniformContinuousOn_iff.mp u _ (half_pos e)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp pos _ (half_pos e),
    Metric.tendstoUniformlyOn_iff.mp (cl.transfer cont match₁ i endTime).1 _ r] with n k g
  rintro ⟨t,x⟩ ⟨a₁,b₁⟩
  have y := Icc_subset_Ioo i endTime a₁
  have y₁ : H t∈Icc 0 1 := ((cl.link cont match₁).right y).1
  have y₂ := (ps n).range (Ioo_subset_Icc_self y)
  have endTime₁ := h (H t,x) ⟨y₁,b₁⟩ ((ps n).time t,x) ⟨y₂,b₁⟩
    (by rw [Prod.dist_eq];exact max_lt (g _ a₁) (by simpa using r))
  have endTime₂ := k ((ps n).time t,x) ⟨y₂,b₁⟩
  simp only [Function.uncurry_apply_pair,(ps n).left (Ioo_subset_Icc_self y)] at endTime₁ endTime₂ ⊢
  rw [match₂ _ y _ b₁]
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add endTime₁ endTime₂).trans_eq (add_halves _))

theorem uniform {G : Set ℝ} (h : G ⊆ Icc a b) : Phase.Pullback.Uniform a b G F X := by
  have u := Metric.tendstoUniformlyOn_iff.mp (cl.positions cont match₁ i endTime cy match₂ pos)
  constructor
  · intro x v
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε e
    exact (u _ e).mono fun n s t k => s (t,x) ⟨k,Icc_subset_Icc le_rfl (by norm_num) v⟩
  · intro t v
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε e
    exact (u _ e).mono fun n s x k => s (t,x) ⟨h v,k⟩

end Clocks
end Material
end Recovery

end

/-! ## Continuity of the recovered positions at fixed labels -/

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

namespace Clocks
variable (cl : Clocks ps τ m₁)
include cl
variable {W₁ : ℝ → ℝ}
  (cont : ContinuousOn W₁ (Ioo 0 T))
  (match₁ : ∀ᵐ t,t∈Ioo 0 1 → 0<deriv τ t → τ t∈Ioo 0 T → W₁ (τ t)=m₁ t)

variable {Y X : ℝ → ℝ → ℝ}
  (i : 0<a) (endTime : b<T)
  (cy : ContinuousOn (Function.uncurry Y) (Icc 0 1 ×ˢ Icc 0 3))
  (match₂ : ∀ t∈Ioo 0 T,∀ x∈Icc 0 3,
    X t x=Y (inverse (m₁ 0) (T+m₁ 0-m₁ 1) W₁ t) x)
include cont match₁ i endTime cy match₂

theorem regular : Phase.Pullback.regular a b X := by
  have e : Icc a b ⊆ Ioo 0 T := Icc_subset_Ioo i endTime
  let H := inverse (m₁ 0) (T+m₁ 0-m₁ 1) W₁
  have u : ContinuousOn H (Icc a b) :=
    ((continuousOn_const.add continuousOn_id).sub (cont.mono e)).div_const _
  intro x h
  have k : x∈Icc (0:ℝ) 3 := Icc_subset_Icc le_rfl (by norm_num) h
  have l : MapsTo (fun t => (H t,x)) (Icc a b) (Icc 0 1 ×ˢ Icc 0 3) :=
    fun t s => ⟨((cl.link cont match₁).right (e s)).1,k⟩
  exact (cy.comp (u.prodMk (continuousOn_const (c:=x))) l).congr
    (fun t v => match₂ _ (e v) _ k)

end Clocks
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Clocks.law
#print axioms LengthGrowth.LongChords.Recovery.Material.Clocks.link
#print axioms LengthGrowth.LongChords.Recovery.Material.Clocks.transfer
#print axioms LengthGrowth.LongChords.Recovery.Material.Clocks.regime
#print axioms LengthGrowth.LongChords.Recovery.Material.Clocks.dissipation
#print axioms LengthGrowth.LongChords.Recovery.Material.Clocks.positions
#print axioms LengthGrowth.LongChords.Recovery.Material.Clocks.uniform
#print axioms LengthGrowth.LongChords.Recovery.Material.Clocks.regular
