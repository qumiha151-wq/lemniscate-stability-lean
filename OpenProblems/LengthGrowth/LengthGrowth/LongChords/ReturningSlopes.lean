import LengthGrowth.LongChords.PhasePullback

/-! # Strong return of spatial slopes and the phase primitive error -/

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

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

theorem return_sequence (f : ℝ → ℝ) :
    ∀ᵐ s,∃ v : ℕ → ℝ,Tendsto v atTop (𝓝[≠] s) ∧ ∀ n,f (v n)≤f s := by
  classical
  let unique := fun (z : ℚ×ℚ) (s : ℝ) =>
    s∈Ioo (z.1:ℝ) z.2 ∧ ∀ t∈Ioo (z.1:ℝ) z.2,t≠s → f s<f t
  let witness := fun z => if h : ∃ s,unique z s then h.choose else (0:ℝ)
  have h : ∀ᵐ s : ℝ,s∉Set.range witness := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using (Set.countable_range witness).measure_zero volume
  filter_upwards [h] with s j
  have q (n) : ∃ y : ℝ,y≠s ∧ dist y s<step n ∧ f y≤f s := by
    by_contra! e
    have z := step_pos n
    obtain ⟨a,k,l⟩ := exists_rat_btwn (sub_lt_self s z)
    obtain ⟨b,u,v⟩ := exists_rat_btwn (lt_add_of_pos_right s z)
    have t : unique (a,b) s := by
      refine ⟨⟨l,u⟩,?_⟩
      intro y m r
      apply e y r
      rw [Real.dist_eq,abs_lt]
      change (a:ℝ)<y ∧ y<(b:ℝ) at m
      constructor <;> linarith only [m,k,v]
    have h₀ : ∃ x,unique (a,b) x := ⟨s,t⟩
    have h₁ : unique (a,b) (witness (a,b)) := by
      simp only [witness,dif_pos h₀]
      exact h₀.choose_spec
    apply j
    refine ⟨(a,b),?_⟩
    by_contra d
    exact (t.2 _ h₁.1 d).not_ge (h₁.2 _ t.1 (Ne.symm d)).le
  choose v y using q
  refine ⟨v,tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (y n).1⟩,
    fun n => (y n).2.2⟩
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (y n).2.1.le)
    (step_right.mono_right nhdsWithin_le_nhds)

theorem slope_sq {L : NNReal} (i : LipschitzWith L X) : Phase.Sq 1 (deriv X) := by
  refine ⟨(LocAC.lip i 0 1).intervalIntegrable_deriv,bounded_int ((measurable_deriv _).pow_const 2)
    (K:=(L:ℝ)^2) ?_⟩
  intro x
  rw [abs_pow,←Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_le_of_lipschitz i) _

theorem slope_return {L : NNReal} (i : ∀ t,LipschitzWith L (Y t))
    (v : Continuous (Function.uncurry Y)) :
    ∀ᵐ s,∃ u : ℕ → ℝ,Tendsto u atTop (𝓝[≠] s) ∧
      Tendsto (fun n => rms 1 (fun x => deriv (Y (u n)) x-deriv (Y s) x)) atTop (𝓝 0) := by
  filter_upwards [return_sequence (fun s => Phase.normSq 1 (deriv (Y s)))] with s h
  obtain ⟨u,y,k⟩ := h
  refine ⟨u,y,?_⟩
  have e (x) : Tendsto (fun n => Y (u n) x) atTop (𝓝 (Y s x)) :=
    (v.tendsto (s,x)).comp ((y.mono_right nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
  have g := Evolution.IntervalTests.strong_sq (R:=fun n => deriv (Y (u n))) (slope_sq (i s))
    (Eventually.of_forall fun n => slope_sq (i _)) (by
      intro x _
      have r (s) : prim (deriv (Y s)) x=Y s x-Y s 0 := (LocAC.lip (i s) 0 x).integral_deriv_eq_sub
      simp only [r]
      exact (e x).sub (e _))
    (fun d m => Eventually.of_forall fun n => (k n).trans_lt (lt_add_of_pos_right _ m))
  simpa only [Real.sqrt_zero] using! g.sqrt

end Balance
end Material
end Recovery

end

/-! ## Second order control of the change of primitive -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

theorem prim_error {L : NNReal} (i : LipschitzWith L φ) (x y : ℝ) :
    |prim φ y-prim φ x-φ x*(y-x)|≤L*(y-x)^2 := by
  have h := i.continuous
  have q : (∫ t in x..y,(φ t-φ x))=prim φ y-prim φ x-φ x*(y-x) := by
    rw [intervalIntegral.integral_sub (h.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul,prim,prim,
      intervalIntegral.integral_interval_sub_left (h.intervalIntegrable _ _) (h.intervalIntegrable _ _),
      mul_comm (φ x)]
  rw [←q,←sq_abs (y-x),pow_two,←mul_assoc,←Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro z b
  rw [Real.norm_eq_abs,←Real.dist_eq]
  apply (i.dist_le_mul _ _).trans
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  rw [Real.dist_eq]
  rcases le_total x y with e|e
  · rw [uIoc_of_le e] at b
    rw [abs_of_nonneg (sub_nonneg.mpr e),abs_of_nonneg (sub_nonneg.mpr b.1.le)]
    exact sub_le_sub b.2 le_rfl
  rw [uIoc_of_ge e] at b
  rw [abs_of_nonpos (sub_nonpos.mpr e),abs_of_nonpos (sub_nonpos.mpr b.2)]
  exact neg_le_neg (sub_le_sub b.1.le le_rfl)

theorem rms_lip {L : NNReal} (c : LipschitzWith L f)
    (i : Continuous A₀) (j : Continuous A₄) :
    rms 1 (fun x => f (A₄ x)-f (A₀ x))≤L*rms 1 (fun x => A₄ x-A₀ x) := by
  rw [rms,Real.sqrt_le_iff,mul_pow,rms_sq zero_lt_one]
  refine ⟨mul_nonneg (NNReal.coe_nonneg _) (rms_nonneg _ _),?_⟩
  rw [Phase.normSq,Phase.normSq,←intervalIntegral.integral_const_mul]
  have q : Continuous (fun x => (f (A₄ x)-f (A₀ x))^2) :=
    ((c.continuous.comp j).sub (c.continuous.comp i)).pow 2
  apply intervalIntegral.integral_mono_on zero_le_one (q.intervalIntegrable _ _)
    (((j.sub i).pow 2).intervalIntegrable _ _ |>.const_mul _)
  intro x _
  rw [Pi.pow_apply,Pi.sub_apply,←sq_abs (f _-f _),←sq_abs (A₄ x-A₀ x),←mul_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  simpa only [Real.dist_eq] using c.dist_le_mul (A₄ x) (A₀ x)

def fluctuation (φ A₀ A₄ : ℝ → ℝ) (x) :=
  pulled φ A₄ x-pulled φ A₀ x-φ (A₀ x)*(A₄ x-A₀ x)

theorem remainder_bound {L : NNReal} (h : LipschitzWith L φ)
    (i : Continuous A₀) (j : Continuous A₄) (q : IntervalIntegrable Z volume 0 1)
    (b : ∀ x,|Z x|≤C) :
    |pair Z (fluctuation φ A₀ A₄)|≤C*L*rms 1 (fun x => A₄ x-A₀ x)^2 := by
  have a : 0≤C := (abs_nonneg _).trans (b 0)
  have d := prim_cont h.continuous
  have z : Continuous (fluctuation φ A₀ A₄) :=
    ((d.comp j).sub (d.comp i)).sub ((h.continuous.comp i).mul (j.sub i))
  rw [pair,rms_sq zero_lt_one,Phase.normSq,←intervalIntegral.integral_const_mul]
  apply (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
  apply intervalIntegral.integral_mono_on zero_le_one (q.mul_continuousOn z.continuousOn).abs
    (((j.sub i).pow 2).intervalIntegrable _ _ |>.const_mul _)
  intro x _
  rw [abs_mul,mul_assoc]
  exact mul_le_mul (b x) (prim_error h (A₀ x) (A₄ x)) (abs_nonneg _) a

end Balance
end Material
end Recovery

end

/-! ## Remainder in the two-time identity -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

theorem cross_error (i : Continuous A₀) (j : Continuous A₄) (k : Continuous φ)
    (a : Phase.Sq 1 Z) (b : Phase.Sq 1 R) :
    pair R (fun x => pulled φ A₄ x-pulled φ A₀ x) -
      (pair (loadTest φ A₀ Z) A₄-pair (loadTest φ A₀ Z) A₀)=
    pair (fun x => R x-Z x) (fun x => pulled φ A₄ x-pulled φ A₀ x)+
      pair Z (fluctuation φ A₀ A₄) := by
  let f : ℝ → ℝ := fun x => pulled φ A₄ x-pulled φ A₀ x
  have e : Continuous f := ((prim_cont k).comp j).sub ((prim_cont k).comp i)
  have u : pair (fun x => R x-Z x) f=pair R f-pair Z f := by
    simp only [pair,sub_mul,intervalIntegral.integral_sub (b.prod (ct_sq e)) (a.prod (ct_sq e))]
  have v : pair Z (fluctuation φ A₀ A₄)=pair Z f-
      Phase.pair 1 (loadTest φ A₀ Z) (fun x => A₄ x-A₀ x) := by
    have w : fluctuation φ A₀ A₄=fun x => f x-φ (A₀ x)*(A₄ x-A₀ x) := rfl
    rw [w,pair,pair,Phase.pair]
    simp only [mul_sub (Z _) (f _) (_*_)]
    rw [intervalIntegral.integral_sub (a.prod (ct_sq e))
      (a.prod (ct_sq (f:=fun x => φ (A₀ x)*(A₄ x-A₀ x)) ((k.comp i).mul (j.sub i))))]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    simp only [loadTest]
    ring
  rw [u,v,←Phase.pair_change (show Phase.Sq 1 (loadTest φ A₀ Z) from sq_ct (k.comp i) a) (ct_sq j) (ct_sq i)]
  simp only [f,pair,Phase.pair]
  ring

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.return_sequence
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.slope_sq
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.slope_return
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.prim_error
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.rms_lip
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.remainder_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.cross_error
