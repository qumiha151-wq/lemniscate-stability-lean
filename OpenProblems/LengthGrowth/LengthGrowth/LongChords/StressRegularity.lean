import LengthGrowth.LongChords.StressPairing

/-! # Square-integrable derivatives of the continuous limiting stress -/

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

namespace Dissipation
open Label Label.Geometry Average
variable {B : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

namespace Gradient
open Frenet Phase.Time Evolution.IntervalTests
variable {W₁ W₂ : ℝ → ℝ} {B : ℝ}

theorem dense_smooth : Dense (smooth : Set L) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro v k
  have a : ∀ f,ContDiff ℝ 1 f →
      Frenet.functional (fun _ => 0) f=inner ℝ (embed 1 f) v := by
    intro f j
    have m : embed 1 f∈smooth := ⟨f,j,rfl⟩
    rw [(Submodule.mem_orthogonal _ _).mp k _ m]
    simp [Frenet.functional,Average.pair]
  have e := integral_rep v continuous_const a
  have h := Phase.Time.identify zero_lt_one v e
  apply Lp.ext
  apply EventuallyEq.trans _ (Lp.coeFn_zero _ _ _).symm
  simpa only [deriv_const',Pi.zero_def] using h

theorem approximate (v : L) :
    ∃ f : ℕ → ℝ → ℝ,(∀ n,ContDiff ℝ 1 (f n)) ∧
      Tendsto (fun n => embed 1 (f n)) atTop (𝓝 v) := by
  obtain ⟨y,h,p⟩ := mem_closure_iff_seq_limit.mp (dense_smooth v)
  choose f j r using fun n => (show ∃ g : ℝ → ℝ,ContDiff ℝ 1 g ∧ embed 1 g=y n from h n)
  exact ⟨f,j,p.congr' (Eventually.of_forall fun n => (r n).symm)⟩

def onTests (a : Continuous W₁) (h : Estimate W₁ B) : smooth →ₗ[ℝ] ℝ where
  toFun y := Frenet.functional W₁ (toTest y)
  map_add' y z := by
    rw [←f_add a (test_ct y) (test_ct z)]
    apply h.respects a (test_ct _) ((test_ct _).add (test_ct _))
    rw [test_exact,add (test_ct y).continuous (test_ct z).continuous,test_exact,test_exact]
    rfl
  map_smul' c y := by
    simp only [RingHom.id_apply,smul_eq_mul]
    rw [←f_smul (test_ct y)]
    apply h.respects a (test_ct _) (contDiff_const.mul (test_ct y))
    rw [test_exact,smul (test_ct _).continuous,test_exact]
    rfl

theorem represent (a : Continuous W₁) (h : Estimate W₁ B) :
    ∃ v : L,∀ f,ContDiff ℝ 1 f → Frenet.functional W₁ f=inner ℝ (embed 1 f) v := by
  have k (y : smooth) : ‖onTests a h y‖≤B*‖y‖ := by
    rw [Real.norm_eq_abs]
    have t := h _ (test_ct y)
    rw [test_exact] at t
    exact t
  let L₀ := (onTests a h).mkContinuous B k
  have d : DenseRange (smooth.subtypeL : smooth → L) := by
    change Dense (Set.range (fun x : smooth => (x:L)))
    exact dense_smooth.mono (fun x u => ⟨⟨x,u⟩,rfl⟩)
  have i : IsUniformInducing (smooth.subtypeL : smooth → L) := isometry_subtype_coe.isUniformInducing
  let M₁ := L₀.extend smooth.subtypeL
  refine ⟨(InnerProductSpace.toDual ℝ L).symm M₁,fun f p => ?_⟩
  let y : smooth := ⟨embed 1 f,f,p,rfl⟩
  rw [real_inner_comm,InnerProductSpace.toDual_symm_apply]
  change _ = L₀.extend smooth.subtypeL (smooth.subtypeL y)
  rw [L₀.extend_eq d i y]
  exact h.respects a p (test_ct y) (test_exact y).symm
end Gradient
end Dissipation
end Material
end Recovery

end

/-! ## Absolute continuity and the square-integrable stress derivative -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Dissipation
open Label Label.Geometry Average
variable {B : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

namespace Gradient
open Frenet Phase.Time Evolution.IntervalTests
variable {W₁ W₂ : ℝ → ℝ} {B : ℝ}

theorem Estimate.regular (a : Continuous W₁) (h : Estimate W₁ B) : Phase.AC2 1 W₁ := by
  obtain ⟨v,p⟩ := represent a h
  have k := integral_rep v a p
  have j := Phase.Time.identify zero_lt_one v k
  constructor
  · apply (absolutelyContinuousOnInterval_iff _ _ _).mpr
    intro ε e
    obtain ⟨δ,b,l⟩ := (absolutelyContinuousOnInterval_iff _ _ _).mp (prim_ac v) ε e
    refine ⟨δ,b,fun E i m => ?_⟩
    apply lt_of_eq_of_lt _ (l E i m)
    apply Finset.sum_congr rfl
    intro n r
    obtain ⟨x,y⟩ := i.1 n r
    rw [uIcc_of_le zero_le_one] at x y
    rw [prim,prim,k _ x,k _ y,dist_sub_right]
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  have q := (memLp_two_iff_integrable_sq (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v)
  apply q.congr
  filter_upwards [j] with t i
  exact congrArg (·^2) i

theorem parts (h : Phase.AC2 1 W₁) (a : ContDiff ℝ 1 f) :
    Frenet.functional W₁ f=Average.pair f (deriv W₁) :=
  (a.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul h.1).symm
end Gradient
end Dissipation
end Material
end Recovery

end

/-! ## Scalar stress estimates from the quadratic inequality -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Dissipation
open Label Label.Geometry Average
variable {B : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

namespace Gradient
open Frenet Phase.Time Evolution.IntervalTests
variable {W₁ W₂ : ℝ → ℝ} {B : ℝ}

variable {R₀ : ℝ → ℝ} {α : ℝ} {L₁ : Field → ℝ}

theorem scalar_bound {d : ℝ} (a : 0<α) (r : 0≤x)
    (k : ∀ t : ℝ, α*(2*(t*y)-B*(t^2*x^2))≤d) :
    |y|≤((d/α+B)/2)*x := by
  rcases r.eq_or_lt with h|h
  · have u (t : ℝ) : 2*t*y≤d/α := by
      apply (le_div_iff₀ a).mpr
      have e := k t
      rw [←h] at e
      linarith only [e]
    have j : y=0 := by
      by_contra l
      have w := u ((d/α+1)/y)
      rw [mul_assoc,div_mul_cancel₀ _ l] at w
      linarith only [w,u 0]
    rw [j,abs_zero,←h,mul_zero]
  have m (t : ℝ) : 2*(t*y)-B*(t^2*x^2)≤d/α :=
    (le_div_iff₀ a).mpr (by rw [mul_comm];exact k _)
  have i := mul_le_mul_of_nonneg_right (m (1/x)) r
  have j := mul_le_mul_of_nonneg_right (m (-1/x)) r
  rw [abs_le]
  constructor <;> field_simp at i j ⊢ <;> linarith only [i,j]

theorem component (a : Continuous W₁) (b : Continuous q) (h : 0<α)
    (k : ∀ f : ℝ → ℝ,ContDiff ℝ 1 f →
      α*(2*Frenet.functional W₁ f-Average.pair q (fun x => f x^2))≤D) :
    Phase.AC2 1 W₁ := by
  obtain ⟨K,p⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn b.continuousOn
  apply Estimate.regular (B:=(D/α+K)/2) a
  intro f i
  apply scalar_bound h (norm_nonneg _)
  intro t
  have y := k (fun x => t*f x) (contDiff_const.mul i)
  rw [f_smul i] at y
  apply le_trans _ y
  apply mul_le_mul_of_nonneg_left (sub_le_sub_left _ _) h.le
  rw [norm_sq (ct_sq i.continuous),Evolution.sq,total,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_const_mul]
  have l : Continuous (fun x => q x*(t*f x)^2) :=
    b.mul ((continuous_const.mul i.continuous).pow 2)
  have u : Continuous (fun x => K*(t^2*f x^2)) :=
    continuous_const.mul (continuous_const.mul (i.continuous.pow 2))
  apply intervalIntegral.integral_mono_on zero_le_one (l.intervalIntegrable _ _) (u.intervalIntegrable _ _)
  intro x j
  simp only [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) ((Real.norm_eq_abs _).symm.trans_le
    (p x j))) (by positivity)
end Gradient
end Dissipation
end Material
end Recovery

end

/-! ## Both components of the stress have square-integrable derivatives -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Dissipation
open Label Label.Geometry Average
variable {B : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

namespace Gradient
open Frenet Phase.Time Evolution.IntervalTests
variable {W₁ W₂ : ℝ → ℝ} {B : ℝ}

variable {R₀ : ℝ → ℝ} {α : ℝ} {L₁ : Field → ℝ}

theorem normal_ct (a : Data m R₀ W₁ W₂) (i : Continuous f) (j : Continuous g) :
    Continuous (normalForm m R₀ W₁ W₂ f g) := by
  have k (x) : R₀ x^2≠0 := pow_ne_zero _ (a.pos x).ne'
  have h := a.one.div (a.root.pow 2) k
  have l := a.two.div (a.root.pow 2) k
  have d : Continuous (density m R₀) := continuous_const.div
    (continuous_const.mul (a.root.pow 2)) (fun x => mul_ne_zero Oscillation.Rotor.cycle.mean_pos.ne' (k x))
  exact (d.div_const _).mul ((continuous_const.mul (((i.mul h).add (j.mul l)).pow 2)).add
    (((j.mul h).sub (i.mul l)).pow 2))

theorem plain (k : Lower m α R₀ W₁ W₂ L₁)
    (i : ContDiff ℝ 1 f) (j : ContDiff ℝ 1 g) :
    α*(2*(Frenet.functional W₁ f+Frenet.functional W₂ g)-total (normalForm m R₀ W₁ W₂ f g))≤L₁ 1 := by
  have p := k f g (fun _ => 1) i j contDiff_const (fun _ _ => zero_le_one)
  have e : field (fun _ => 1)=1 := by ext;exact field_eq continuousOn_const _
  simpa only [dualValue,Average.pair_const,one_mul,e] using p

theorem regularity (a : Data m R₀ W₁ W₂) (h : 0<α) (k : Lower m α R₀ W₁ W₂ L₁) :
    Phase.AC2 1 W₁ ∧ Phase.AC2 1 W₂ := by
  have e (W : ℝ → ℝ) : Frenet.functional W (fun _ => 0)=0 := by
    simp [Frenet.functional,Average.pair]
  constructor
  · apply component (α:=α) (D:=L₁ 1) a.one (normal_ct a
      (continuous_const (y:=1)) (continuous_const (y:=0))) h
    intro f i
    have p := plain k i (contDiff_const (c:=0))
    rw [e,add_zero] at p
    refine le_trans (le_of_eq ?_) p
    congr 2
    apply intervalIntegral.integral_congr
    intro x _
    simp only [normalForm,costForm,parallelPart,transversePart]
    ring
  apply component (α:=α) (D:=L₁ 1) a.two (normal_ct a
    (continuous_const (y:=0)) (continuous_const (y:=1))) h
  intro f i
  have p := plain k (contDiff_const (c:=0)) i
  rw [e,zero_add] at p
  refine le_trans (le_of_eq ?_) p
  congr 2
  apply intervalIntegral.integral_congr
  intro x _
  simp only [normalForm,costForm,parallelPart,transversePart]
  ring
end Gradient
end Dissipation
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.dense_smooth
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.approximate
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.represent
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.Estimate.regular
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.parts
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.scalar_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.component
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.normal_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.plain
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.regularity
