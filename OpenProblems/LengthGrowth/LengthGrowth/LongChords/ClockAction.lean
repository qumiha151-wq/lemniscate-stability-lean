import LengthGrowth.LongChords.ForceEstimates

/-! # Bounded velocity action of the limiting curves -/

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

def action (m : ℝ) (L₁ : Field → ℝ) (X R φ : ℝ → ℝ) :=
  flux L₁ (fun x => φ x*deriv X x)/m+pair φ R

structure Row (C K B m : ℝ) (L₁ : Field → ℝ) (X R : ℝ → ℝ) : Prop where
  lip : LipschitzWith C.toNNReal X
  nonneg : 0≤C
  mass : 0<m
  inverse : 1/m≤K
  pos : Positive B L₁
  cap : 0≤B
  rate : Affordable K B R

def allowance (C K B : ℝ) := 4*B*C*K+(1+B*forcePrice K B)

theorem Row.nonnegative (a : Row C K B m L₁ X R) : 0≤allowance C K B := by
  have g := Oscillation.Rotor.cycle.mean_pos
  have k := (one_div_pos.mpr a.mass).le.trans a.inverse
  have c := a.nonneg
  have b := a.cap
  unfold allowance forcePrice
  positivity

theorem norm_budget (a : Affordable K B R) : norm₁ R≤1+B*forcePrice K B := by
  have e : (∫ x in (0:ℝ)..1,|R x|)≤∫ x in (0:ℝ)..1,1+R x^2 := by
    apply intervalIntegral.integral_mono_on zero_le_one a.1.1.abs (intervalIntegrable_const.add a.1.2)
    intro x _
    nlinarith only [sq_abs (R x),sq_nonneg (|R x|-1/2)]
  rw [intervalIntegral.integral_add intervalIntegrable_const a.1.2,intervalIntegral.integral_const,
    sub_zero,one_smul] at e
  exact e.trans (add_le_add_right a.2 _)

theorem Row.size (a : Row C K B m L₁ X R) (h : Continuous φ) (j : 0≤D)
    (l : ∀ x∈Icc 0 1,|φ x|≤D) :
    |action m L₁ X R φ|≤allowance C K B*D := by
  have k := product_slope a.lip h
  have b := a.cap
  have r := (one_div_pos.mpr a.mass).le.trans a.inverse
  have z : norm₁ (fun x => φ x*deriv X x)≤D*C := by
    have t : (∫ x in (0:ℝ)..1,|φ x*deriv X x|)≤∫ _ in (0:ℝ)..1,D*C := by
      apply intervalIntegral.integral_mono_on zero_le_one k.abs intervalIntegrable_const
      intro x i
      have v : |deriv X x|≤C := by
        simpa only [Real.norm_eq_abs,Real.coe_toNNReal _ a.nonneg] using
          norm_deriv_le_of_lipschitz (x₀:=x) a.lip
      rw [abs_mul]
      exact mul_le_mul (l x i) v (abs_nonneg _) j
    rw [intervalIntegral.integral_const,sub_zero,one_smul] at t
    exact t
  unfold action allowance
  rw [add_mul]
  apply (abs_add_le _ _).trans (add_le_add _ _)
  · rw [abs_div,abs_of_pos a.mass,div_eq_mul_one_div]
    have p := (flux_bound a.pos b k).trans (mul_le_mul_of_nonneg_left z (by positivity))
    exact (mul_le_mul p a.inverse (one_div_pos.mpr a.mass).le
      (by have := a.nonneg;positivity)).trans_eq (by ring)
  rw [←sub_zero (pair φ R)]
  have y : pair (fun _ => 0) R=0 := by rw [pair_const,zero_mul]
  have t := derivative_dist h (continuous_const (y:=0)) a.rate.1.1
    (B:=D) (fun x i => by simpa only [sub_zero] using l x i)
  rw [Real.dist_eq,y] at t
  exact t.trans ((mul_le_mul_of_nonneg_left (norm_budget a.rate) j).trans_eq (mul_comm _ _))

theorem Row.sub (a : Row C K B m L₁ X R) (h : Continuous φ) (l : Continuous ψ) :
    action m L₁ X R φ-action m L₁ X R ψ=action m L₁ X R (fun x => φ x-ψ x) := by
  have u : IntervalIntegrable (fun x => φ x*R x) volume 0 1 := a.rate.1.1.continuousOn_mul h.continuousOn
  have v : IntervalIntegrable (fun x => ψ x*R x) volume 0 1 := a.rate.1.1.continuousOn_mul l.continuousOn
  simp only [action,pair,sub_mul,flux_sub a.pos (product_slope a.lip h) (product_slope a.lip l),
    intervalIntegral.integral_sub u v,sub_div]
  ring
end Balance
end Material
end Recovery

end

/-! ## Actual limiting curves have a bounded action on the common clock -/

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

def actingAt (m₁ : ℝ → ℝ) (ν : ℝ → Field → ℝ) (Y U : ℝ → ℝ → ℝ)
    (φ : ℝ → ℝ) (t) := action (m₁ t) (ν t) (Y t) (U t) φ

structure Trace (C K B : ℝ) (m₁ : ℝ → ℝ) (ν : ℝ → Field → ℝ)
    (Y U : ℝ → ℝ → ℝ) : Prop where
  space : ∀ t,LipschitzWith C.toNNReal (Y t)
  loop : ∀ t,Periodic (Y t)
  motion : Continuous (Function.uncurry Y)
  uniform : ∀ t,TendstoUniformly Y (Y t) (𝓝 t)
  rows : ∀ᵐ t ∂clockVol,Row C K B (m₁ t) (ν t) (Y t) (U t)
  test : ∀ φ : ℝ → ℝ,ContDiff ℝ 1 φ → Periodic φ →
    Integrable (actingAt m₁ ν Y U φ) clockVol ∧
    ∀ t∈Icc (0:ℝ) 1,pair φ (Y t)-pair φ (Y 0)=prim (actingAt m₁ ν Y U φ) t

theorem trace (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (i : Converge ps (u₁.pos J) C Y)
    (j : AxisChoice J U (limit1 m₁ Y₁ Y₂) (limit2 m₁ Y₁ Y₂)) :
    Trace C (bound c M) (T+M^2) m₁ ν (lift Y) (forceAt m₁ τ Y₁ Y₂ U) := by
  refine ⟨lip i,period _,joint i,lift_time i,?_,?_⟩
  · filter_upwards [on_clock,affordable v₁ d j] with t k r
    have l := (frameAt u₁ first 0 t k).large
    have m := mass_limit_pos v₁ k
    have u : 1/m₁ t≤bound c M := by
      rw [div_le_iff₀ m,mul_comm]
      exact (div_le_iff₀ (zero_lt_one.trans_le l)).mp (v₁.positive_mass k)
    exact ⟨lip i t,c_nonneg i,m,u,d.positive t,(ps 0).span_pos.le.trans (ps 0).span_up,r⟩
  intro φ h l
  obtain ⟨a,b,e⟩ := weak_equation v₁ d i j φ h l
  have f (t) (k : t∈Icc 0 1) : velocityLimit m₁ τ ν Y₁ Y₂ Y U φ t =
      actingAt m₁ ν (lift Y) (forceAt m₁ τ Y₁ Y₂ U) φ t := by
    rw [velocityLimit,advects i d h l k,actingAt,action,force_identity]
  refine ⟨(a.add b).congr (on_clock.mono f),?_⟩
  have eq (t) (k : t∈Icc 0 1) : pair φ (lift Y t)=pair φ (Y t) := by
    apply intervalIntegral.integral_congr
    intro x u
    rw [uIcc_of_le zero_le_one] at u
    exact congrArg (φ x*·) (lift_eq i k (window3 u))
  intro t k
  rw [eq t k,eq 0 (left_mem_Icc.mpr zero_le_one),e t k]
  apply intervalIntegral.integral_congr
  intro x u
  rw [uIcc_of_le k.1] at u
  exact f x ⟨u.1,u.2.trans k.2⟩
end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Row.nonnegative
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.norm_budget
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Row.size
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Row.sub
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.trace
