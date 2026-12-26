import LengthGrowth.LongChords.PhaseSubstitution

/-! # Uniform physical convergence and weak convergence of the loss -/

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
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Transport
variable {Δ m₀ : ℝ} {τ m M H : ℝ → ℝ} {G : Set ℝ}
variable {S Q B E : ℕ → ℝ → ℝ}

structure Parametrization (T : ℝ) (τ : ℝ → ℝ) (S Q : ℕ → ℝ → ℝ) : Prop where
  uniform : TendstoUniformlyOn S τ atTop (Icc 0 1)
  range : ∀ n,MapsTo (Q n) (Ioo 0 T) (Icc 0 1)
  right : ∀ n,∀ x∈Ioo 0 T,S n (Q n x)=x

theorem Parametrization.pull (p : Parametrization T τ S Q)
    (i : 0<a) (j : b<T) (k : TendstoUniformlyOn B f atTop (Icc 0 1))
    (l : ContinuousOn g (Ioo 0 T))
    (e : ∀ t∈Icc 0 1,τ t∈Ioo 0 T → g (τ t)=f t) :
    TendstoUniformlyOn (fun n => B n ∘ Q n) g atTop (Icc a b) := by
  obtain ⟨c,h,r⟩ := exists_between i
  obtain ⟨d,s,t⟩ := exists_between j
  have z : Icc c d ⊆ Ioo 0 T := Icc_subset_Ioo h t
  have v := isCompact_Icc.uniformContinuousOn_of_continuous (l.mono z)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε o
  obtain ⟨δ,w,m⟩ := Metric.uniformContinuousOn_iff.mp v _ (half_pos o)
  have q := lt_min w (lt_min (sub_pos.mpr r) (sub_pos.mpr s))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp p.uniform _ q,
    Metric.tendstoUniformlyOn_iff.mp k _ (half_pos o)] with n f₁ g₁
  intro x y
  have u : x∈Icc c d := Icc_subset_Icc r.le s.le y
  have a := p.range n (z u)
  have b := f₁ _ a
  rw [p.right n _ (z u),dist_comm,lt_min_iff,lt_min_iff] at b
  obtain ⟨b₁,b₂,b₃⟩ := b
  rw [Real.dist_eq] at b₂ b₃
  have m₁ : τ (Q n x)∈Icc c d :=
    ⟨by linarith only [y.1,le_abs_self (x-τ (Q n x)),b₂],
      by linarith only [y.2,neg_le_abs (x-τ (Q n x)),b₃]⟩
  have m₂ := m _ u _ m₁ b₁
  rw [e _ a (z m₁)] at m₂
  exact (dist_triangle _ _ _).trans_lt (by
    simpa only [add_halves,Function.comp_apply] using add_lt_add m₂ (g₁ _ a))

theorem Link.uniform (z₁ : Link T Δ τ m M) (p : Parametrization T τ S Q)
    (i : 0<a) (j : b<T) (k : TendstoUniformlyOn B m atTop (Icc 0 1))
    (e : ∀ n,∀ x∈Ioo 0 T,B n (Q n x)=E n x) :
    TendstoUniformlyOn Q (inverse (m 0) Δ M) atTop (Icc a b) ∧
    TendstoUniformlyOn E M atTop (Icc a b) := by
  have g : ContinuousOn (inverse (m 0) Δ M) (Ioo 0 T) :=
    ((continuousOn_const.add continuousOn_id).sub z₁.cont).div_const _
  have c : TendstoUniformlyOn (fun _ : ℕ => id) (id : ℝ → ℝ) atTop (Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε h => Eventually.of_forall fun _ _ _ => by simpa using h
  refine ⟨p.pull i j c g (fun _ => z₁.left),?_⟩
  apply (p.pull i j k z₁.cont (fun _ => z₁.all)).congr
  exact Eventually.of_forall fun n _ l => e n _ (Icc_subset_Ioo i j l)

end Transport
end Phase

end

/-! ## Weak energy-loss convergence against absolutely continuous functions -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Transport
variable {Δ m₀ : ℝ} {τ m M H : ℝ → ℝ} {G : Set ℝ}
variable {S Q B E : ℕ → ℝ → ℝ}
def loss (a b : ℝ) (f g : ℝ → ℝ) := ∫ x in a..b,g x*(-deriv f x)

def Falling (a b : ℝ) (f : ℝ → ℝ) :=
  AbsolutelyContinuousOnInterval f a b ∧ AntitoneOn f (Icc a b)

theorem loss_parts (p : AbsolutelyContinuousOnInterval g a b)
    (q : AbsolutelyContinuousOnInterval f a b) :
    loss a b f g = (∫ x in a..b,deriv g x*f x)-(g b*f b-g a*f a) := by
  simp only [loss,mul_neg,intervalIntegral.integral_neg]
  rw [p.integral_mul_deriv_eq_deriv_mul q]
  ring

theorem loss_ac (l : a≤b) (h : TendstoUniformlyOn E M atTop (Icc a b))
    (u : ∀ n,Falling a b (E n)) (v : Falling a b M)
    (r : AbsolutelyContinuousOnInterval f a b) :
    Tendsto (fun n => loss a b (E n) f) atTop (𝓝 (loss a b M f)) := by
  have m : Tendsto (fun n => ∫ x in a..b,deriv f x*E n x)
      atTop (𝓝 (∫ x in a..b,deriv f x*M x)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun x => |deriv f x| * (|M x| +1))
    · exact Eventually.of_forall fun n =>
        (r.intervalIntegrable_deriv.mul_continuousOn (u n).1.continuousOn).def'.aestronglyMeasurable
    · filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one] with n i
      filter_upwards with x j
      have b := i x (by rw [uIoc_of_le l] at j;exact Ioc_subset_Icc_self j)
      rw [dist_comm,Real.dist_eq] at b
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (by linarith only [b,abs_sub_abs_le_abs_sub (E n x) (M x)])
        (abs_nonneg _)
    · exact r.intervalIntegrable_deriv.abs.mul_continuousOn
        (v.1.continuousOn.abs.add continuousOn_const)
    filter_upwards with x j
    exact tendsto_const_nhds.mul (h.tendsto_at (by
      rw [uIoc_of_le l] at j;exact Ioc_subset_Icc_self j))
  simp only [loss_parts r (u _).1,loss_parts r v.1]
  exact m.sub ((tendsto_const_nhds.mul (h.tendsto_at (right_mem_Icc.mpr l))).sub
    (tendsto_const_nhds.mul (h.tendsto_at (left_mem_Icc.mpr l))))

theorem polynomial_ac (p : Polynomial ℝ) :
    AbsolutelyContinuousOnInterval (fun x => p.eval x) a b := by
  induction p using Polynomial.induction_on' with
  | add p q i j =>
    simp only [Polynomial.eval_add]
    exact i.add j
  | monomial n x =>
    simp only [Polynomial.eval_monomial]
    apply AbsolutelyContinuousOnInterval.const_mul
    exact ContDiffOn.absolutelyContinuousOnInterval
      ((contDiff_id.pow n).contDiffOn)

end Transport
end Phase

end

/-! ## Continuous tests and the limiting density of bending loss -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Transport
variable {Δ m₀ : ℝ} {τ m M H : ℝ → ℝ} {G : Set ℝ}
variable {S Q B E : ℕ → ℝ → ℝ}

theorem loss_error (l : a≤b) (h : Falling a b M) (p : ContinuousOn f (Icc a b))
    (q : ContinuousOn g (Icc a b)) (e : ∀ x∈Icc a b,|f x-g x|<c) :
    dist (loss a b M f) (loss a b M g)≤c*(M a-M b) := by
  have x := h.1.intervalIntegrable_deriv.neg
  have y := x.continuousOn_mul (p.mono (by rw [uIcc_of_le l]))
  have z := x.continuousOn_mul (q.mono (by rw [uIcc_of_le l]))
  simp only [Pi.neg_apply] at y z
  unfold loss
  rw [dist_eq_norm,←intervalIntegral.integral_sub y z]
  apply le_trans (intervalIntegral.norm_integral_le_integral_norm l)
  have m := intervalIntegral.integral_mono_ae_restrict l (y.sub z).norm (x.const_mul c)
  simp only [Pi.neg_apply] at m
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_neg,
    h.1.integral_deriv_eq_sub,neg_sub] at m
  apply m
  rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t i
  have k : deriv M t≤0 := by
    rw [←derivWithin_of_mem_nhds (Icc_mem_nhds i.1 i.2)]
    exact h.2.derivWithin_nonpos
  rw [Real.norm_eq_abs,←sub_mul,abs_mul,abs_of_nonneg (neg_nonneg.mpr k)]
  exact mul_le_mul_of_nonneg_right (e t (Ioo_subset_Icc_self i)).le (neg_nonneg.mpr k)

theorem loss_continuous (l : a≤b) (h : TendstoUniformlyOn E M atTop (Icc a b))
    (u : ∀ n,Falling a b (E n)) (v : Falling a b M) (q : ContinuousOn f (Icc a b)) :
    Tendsto (fun n => loss a b (E n) f) atTop (𝓝 (loss a b M f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  let K := M a-M b
  have k : 0≤K := sub_nonneg.mpr (v.2 (left_mem_Icc.mpr l) (right_mem_Icc.mpr l) l)
  let δ := ε/(4*(K+1))
  have g : 0<δ := by unfold δ; positivity
  obtain ⟨p,i⟩ := exists_polynomial_near_of_continuousOn a b f q δ g
  have t := (h.tendsto_at (left_mem_Icc.mpr l)).sub (h.tendsto_at (right_mem_Icc.mpr l))
  filter_upwards [Metric.tendsto_nhds.mp (loss_ac l h u v (polynomial_ac p)) _ (half_pos e),
    t.eventually (gt_mem_nhds (lt_add_of_pos_right _ zero_lt_one))] with n m r
  have a₁ := loss_error l (u n) p.continuous.continuousOn q i
  have b₁ := loss_error l v p.continuous.continuousOn q i
  rw [dist_comm] at a₁
  have d : δ*(4*(K+1))=ε := div_mul_cancel₀ _ (by positivity)
  have m₁ := dist_triangle (loss a b (E n) f) (loss a b (E n) (fun x => p.eval x))
    (loss a b M (fun x => p.eval x))
  have m₂ := dist_triangle (loss a b (E n) f) (loss a b M (fun x => p.eval x)) (loss a b M f)
  unfold K at d
  linarith only [a₁,b₁,m,d,g,m₁,m₂,mul_le_mul_of_nonneg_left (le_of_lt r) g.le]

end Transport
end Phase

end

/-! ## Interior clock conclusions for a phase energy -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Transport
variable {Δ m₀ : ℝ} {τ m M H : ℝ → ℝ} {G : Set ℝ}
variable {S Q B E : ℕ → ℝ → ℝ}

theorem Link.physical_convergence {β : ℝ}
    (z₁ : Link T Δ τ m M) (p : Parametrization T τ S Q)
    (i : a∈Ioo 0 T) (j : b∈Ioo 0 T) (l : a≤b)
    (k : TendstoUniformlyOn B m atTop (Icc 0 1))
    (e : ∀ n,∀ x∈Ioo 0 T,B n (Q n x)=E n x)
    (d : 0<β) (m₁ : Time.Energy P β a b M) (u : ∀ n,Falling a b (E n)) :
    Change a b τ (inverse (m 0) Δ M) ∧
      (∀ᵐ t,t∈Ioc (inverse (m 0) Δ M a) (inverse (m 0) Δ M b) → 0<deriv τ t) ∧
      TendstoUniformlyOn Q (inverse (m 0) Δ M) atTop (Icc a b) ∧
      TendstoUniformlyOn E M atTop (Icc a b) ∧
      ∀ f : ℝ → ℝ,ContinuousOn f (Icc a b) →
        Tendsto (fun n => loss a b (E n) f) atTop (𝓝 (loss a b M f)) := by
  obtain ⟨_,_,_,_,_,h⟩ := m₁
  obtain ⟨v,w⟩ := z₁.uniform p i.1 j.2 k e
  exact ⟨z₁.change i j l h.1,z₁.no_stop i j l h.1,v,w,
    fun _ q => loss_continuous l w u ⟨h.1,(Time.decay d h).antitoneOn⟩ q⟩

end Transport
end Phase

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Phase.Transport.Parametrization.pull
#print axioms LengthGrowth.LongChords.Phase.Transport.Link.uniform
#print axioms LengthGrowth.LongChords.Phase.Transport.loss_ac
#print axioms LengthGrowth.LongChords.Phase.Transport.polynomial_ac
#print axioms LengthGrowth.LongChords.Phase.Transport.loss_error
#print axioms LengthGrowth.LongChords.Phase.Transport.loss_continuous
#print axioms LengthGrowth.LongChords.Phase.Transport.Link.physical_convergence
