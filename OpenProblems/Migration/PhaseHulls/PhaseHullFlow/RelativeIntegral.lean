import PhaseHullFlow.RelativeIdentity

/-! # Absorption of the radial derivative over a period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
theorem average_max (p : 0<P) (i : AbsolutelyContinuousOnInterval Q 0 P)
    (j : x∈Icc 0 P) :
    Q x ≤ (∫ y in 0..P,Q y)/P + (∫ y in 0..P,|deriv Q y|) := by
  let L := ∫ y in 0..P,|deriv Q y|
  have t : (∫ _ in (0:ℝ)..P,Q x-L) ≤ ∫ y in 0..P,Q y := by
    apply intervalIntegral.integral_mono_on p.le intervalIntegrable_const
      i.continuousOn.intervalIntegrable
    intro y a
    have r : |Q x-Q y|≤L := by
      rcases le_total x y with w|w
      · rw [abs_sub_comm];exact ordered_osc i j a w
      exact ordered_osc i a j w
    exact sub_le_comm.mp ((le_abs_self _).trans r)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] at t
  exact sub_le_iff_le_add.mp ((le_div_iff₀ p).mpr t)

theorem weighted_sup (p : 0<P) (i : AbsolutelyContinuousOnInterval Q 0 P)
    (v : IntervalIntegrable f volume 0 P) (n : ∀ x∈Icc (0:ℝ) P,0≤f x) :
    (∫ x in 0..P,f x*Q x) ≤
      ((∫ x in 0..P,f x)/P)*(∫ x in 0..P,Q x) +
        (∫ x in 0..P,f x)*(∫ x in 0..P,|deriv Q x|) := by
  refine le_trans (b:=(∫ x in 0..P,f x)*((∫ x in 0..P,Q x)/P+
      (∫ x in 0..P,|deriv Q x|))) ?_ (by exact le_of_eq (by ring))
  rw [←intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_mono_on p.le (v.mul_continuousOn i.continuousOn) (v.mul_const _)
    (fun x j => mul_le_mul_of_nonneg_left (average_max p i j) (n x j))

theorem integral_sq (p : 0<P) (i : Sq P f) : (∫ x in 0..P,f x)^2 ≤ P*normSq P f := by
  let d := ∫ x in 0..P,f x
  have e : (∫ x in 0..P,2*P*d*f x)≤∫ x in 0..P,P^2*f x^2+d^2 :=
    intervalIntegral.integral_mono_on p.le (i.1.const_mul _)
      ((i.2.const_mul _).add intervalIntegrable_const)
      (fun x _ => by linarith only [sq_nonneg (P*f x-d)])
  rw [intervalIntegral.integral_add (i.2.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at e
  unfold d at e
  unfold normSq
  apply le_of_mul_le_mul_left _ p
  linarith only [e]
end Relative
end Angular

end

/-! ## Absorbing the derivative of the angular error -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
def toll (P R : ℝ) (f : ℝ → ℝ) := ∫ x in 0..P,R^2*|f x|
def chargeQ (P R κ : ℝ) := factorQ R κ + 1/P + 2*R^4 + (4/κ)*P*R^4

theorem toll_bound (p : 0<P) (i : Sq P f) (j : normSq P f≤2*d)
    (u : 1≤d) (v : 0<κ) (w : 0<R) :
    factorQ R κ + toll P R f/P + (2/κ)*toll P R f^2 ≤ chargeQ P R κ*d := by
  have m : Sq P (fun x => |f x|) := ⟨i.1.abs,by simpa only [sq_abs] using i.2⟩
  have r := (integral_sq p m)
  simp only [normSq,sq_abs] at r
  have a : toll P R f^2≤P*R^4*(2*d) := by
    unfold toll
    rw [intervalIntegral.integral_const_mul,mul_pow]
    unfold normSq at j
    linarith only [mul_le_mul_of_nonneg_left
      (r.trans (mul_le_mul_of_nonneg_left j p.le)) (sq_nonneg (R^2))]
  have l : toll P R f/P≤(1/P+2*R^4)*d := by
    apply (div_le_iff₀ p).mpr
    rw [mul_right_comm,add_mul,one_div_mul_cancel p.ne']
    linarith only [a,u,sq_nonneg (toll P R f-1),sq_nonneg (toll P R f)]
  have c : 0≤factorQ R κ := by unfold factorQ;positivity
  unfold chargeQ
  rw [show 4/κ=2*(2/κ) by ring]
  linarith only [mul_le_mul_of_nonneg_left u c,l,
    mul_le_mul_of_nonneg_left a (show 0≤2/κ by positivity)]

theorem absorb (i : 0<κ) (z : x^2+y^2=1) (θ m n L : ℝ) :
    L*|si x y θ*(m-n)| ≤ κ/4*diss m n (miss x y θ)+(2/κ)*L^2*miss x y θ := by
  have j := (bounds z θ).1
  have k : (si x y θ*(m-n))^2≤2*miss x y θ*diss m n (miss x y θ) :=
    (mix_sq (circ_aux z θ) m n).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg j (sq_nonneg n))) (by positivity))
  have b : 0≤diss m n (miss x y θ) := diss_nn z θ m n
  apply le_of_mul_le_mul_left _ i
  rw [mul_add,←mul_assoc κ _ (miss _ _ _),←mul_assoc κ (2/κ),mul_div_cancel₀ _ i.ne']
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow L,sq_abs]
  linarith only [mul_le_mul_of_nonneg_left k (sq_nonneg (κ*L)),
    sq_nonneg (κ*(κ/4*diss m n (miss x y θ))-2*L^2*miss x y θ)]
end Relative
end Angular

end

/-! ## An integral inequality independent of the comparison energy -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
theorem one_period (p : 0<P) (v : 0<κ) (w : 0<R) (u : 1≤d)
    (m : AbsolutelyContinuousOnInterval Q 0 P) (n : ∀ x∈Icc (0:ℝ) P,0≤Q x)
    (i : Sq P f) (j : normSq P f≤2*d)
    (l : IntervalIntegrable g volume 0 P) (y : IntervalIntegrable B volume 0 P)
    (z : ∀ᵐ x,x∈uIoc 0 P →
      g x+toll P R f*|deriv Q x| ≤
        (factorQ R κ+(2/κ)*toll P R f^2)*Q x+R^2*|f x| *Q x + B x) :
    (∫ x in 0..P,g x) ≤ chargeQ P R κ*d*(∫ x in 0..P,Q x)+(∫ x in 0..P,B x) := by
  have a := m.intervalIntegrable_deriv.abs.const_mul (toll P R f)
  have b := m.continuousOn.intervalIntegrable (μ:=volume)
  have s := i.1.abs.const_mul (R^2)
  have r := s.mul_continuousOn m.continuousOn
  have o := b.const_mul (factorQ R κ+(2/κ)*toll P R f^2)
  have e := intervalIntegral.integral_mono_ae_restrict p.le (l.add a) ((o.add r).add y) (by
    rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [ae_restrict_of_ae z,ae_restrict_mem measurableSet_Ioc] with x k h
    exact k (by rwa [uIoc_of_le p.le]))
  rw [intervalIntegral.integral_add l a,intervalIntegral.integral_add (o.add r) y,
    intervalIntegral.integral_add o r,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at e
  have c := weighted_sup p m s (fun _ _ => by positivity)
  have h := mul_le_mul_of_nonneg_right (toll_bound p i j u v w)
    (intervalIntegral.integral_nonneg (μ:=volume) p.le n)
  unfold toll at h e
  linarith only [c,h,e]
end Relative
end Angular

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.weighted_sup
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.integral_sq
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.toll_bound
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.absorb
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.one_period
