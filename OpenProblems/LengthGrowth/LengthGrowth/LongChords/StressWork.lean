import LengthGrowth.LongChords.ClockPairings

/-! # Passing to the full projected work with signed truncations -/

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

namespace Equation
open Label Label.Geometry Label.ForceTest Frenet Average Oscillation.Rotor
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {A₁ : Mark → ℝ} {B : ℝ}

open Testing 
variable {F G : ℕ → ℝ → ℝ} {U V₁ : ℝ → ℝ}

theorem tr_le (x : ℝ) (i : 0≤B) : |truncate B x|≤|x| := by
  rw [truncate,abs_le]
  exact ⟨le_max_of_le_right (le_min ((neg_nonpos.mpr (abs_nonneg _)).trans i) (neg_abs_le _)),
    max_le ((neg_nonpos.mpr i).trans (abs_nonneg _)) ((min_le_right _ _).trans (le_abs_self _))⟩

theorem tr_limit (x : ℝ) : Tendsto (fun n : ℕ => truncate n x) atTop (𝓝 x) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop |x|)] with n h
  obtain ⟨l,u⟩ := abs_le.mp h
  rw [truncate,min_eq_right u,max_eq_right l]

theorem tr_tail {z a : ℝ} (i : 0≤B) (p : 0≤a) (h : a*z^2≤D) :
    B*|z*a-truncate B z*a|≤D := by
  rw [←sub_mul,abs_mul,abs_of_nonneg p,←mul_assoc,mul_comm _ a]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ p) h
  unfold truncate
  rcases le_total z (-B) with l|l
  · rw [max_eq_left ((min_le_right _ _).trans l),abs_of_nonpos (sub_nonpos.mpr l)]
    nlinarith [sq_nonneg (z+B/2)]
  rcases le_total z B with r|r
  · rw [min_eq_right r,max_eq_right l,sub_self,abs_zero,mul_zero]
    exact sq_nonneg _
  rw [min_eq_left r,max_eq_right (by linarith),abs_of_nonneg (sub_nonneg.mpr r)]
  nlinarith [sq_nonneg (z-B/2)]

theorem tr_diag {z a : ℕ → ℝ}
    (p : ∀ n,0≤a n) (h : ∀ n,a n*(z n)^2≤D) :
    Tendsto (fun n => z n*a n-truncate n (z n)*a n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    _ ((tendsto_const_nhds (x:=D)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n k
  rw [le_div_iff₀ (by exact_mod_cast k : 0<(n:ℝ)),mul_comm]
  exact tr_tail (Nat.cast_nonneg _) (p n) (h n)

theorem weighted_cap {a z : ℝ} (p : a∈Icc (0:ℝ) B) (h : a*z^2≤D) : |z*a|≤D+B := by
  rw [abs_mul,abs_of_nonneg p.1,mul_comm]
  have y : |z|≤z^2+1 := by nlinarith [sq_nonneg (|z|-1/2),sq_abs z]
  exact (mul_le_mul_of_nonneg_left y p.1).trans
    (by rw [mul_add,mul_one];exact add_le_add h p.2)
end Equation
end Material
end Recovery

end

/-! ## Untruncated projected work on all measurable clock sets -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Equation
open Label Label.Geometry Label.ForceTest Frenet Average Oscillation.Rotor
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {A₁ : Mark → ℝ} {B : ℝ}

open Testing 
variable {F G : ℕ → ℝ → ℝ} {U V₁ : ℝ → ℝ}

theorem remove_truncation {Z : ℕ → ℝ → ℝ}
    (a : ∀ n,ContinuousOn (Z n) (Icc 0 1))
    (j : ∀ n,∀ t∈Icc 0 1,(ps n).alpha t*(Z n t)^2≤D)
    (p : ∀ r : ℕ,
      Integrable (fun s => truncate r (f s)*deriv τ s) clockVol ∧
      ∀ S : Set ℝ,MeasurableSet S →
        Tendsto (fun n => ∫ s in S,truncate r (Z n (trim s))*weights ps n s ∂clockVol)
          atTop (𝓝 (∫ s in S,truncate r (f s)*deriv τ s ∂clockVol))) :
    Passage (fun n t => Z n t*(ps n).alpha t) (fun t => f t*deriv τ t) := by
  have v (r : ℕ) : Passage (fun n t => truncate r (Z n (trim t))*weights ps n t)
      (fun s => truncate r (f s)*deriv τ s) := by
    refine ⟨fun n => ?_,(p r).1,(p r).2⟩
    have b := (truncate_ct r).comp ((a n).comp_continuous trim_ct trim_mem)
    exact ((b.mul (weights_ct ps n)).intervalIntegrable 0 1).1
  have u (n t) (i : t∈Icc 0 1) := weighted_cap ((ps n).speed_bounds t) (j n t i)
  apply Passage.close v _ _ u
  · intro t _
    exact (tr_limit _).mul_const _
  · intro k _ t i
    simp only [weights,trim_eq i]
    exact tr_diag (fun n => ((ps (k n)).speed_bounds t).1) (fun n => j (k n) t i)
  · intro r n t i
    rw [weights,trim_eq i,abs_mul]
    apply (mul_le_mul_of_nonneg_right (tr_le _ (Nat.cast_nonneg _)) (abs_nonneg _)).trans
    rw [←abs_mul]
    exact u n t i
  intro n
  exact (((a n).mul (ps n).alpha_ct).intervalIntegrable_of_Icc zero_le_one).1

theorem projected {J : Projection} {Y : ℝ → ℝ → ℝ}
    (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (h : Continuous φ) (l : Periodic φ)
    (j : AxisChoice J Y (limit1 m₁ Y₁ Y₂) (limit2 m₁ Y₁ Y₂)) :
    Passage (test u₁ (torque J) φ) (fun t => workAt m₁ Y₁ Y₂ Y φ t*deriv τ t) := by
  obtain ⟨B,b⟩ := power_bound u₁ J h l
  apply (remove_truncation (power_ct u₁ J h) b
    (fun r => power_clipped v₁ h l j (Nat.cast_nonneg r))).congr _ (EventuallyEq.rfl)
  intro n t _
  exact div_mul_cancel₀ _ (alpha_positive (ps n) t).ne'
end Equation
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.tr_le
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.tr_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.tr_tail
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.tr_diag
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.weighted_cap
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.remove_truncation
#print axioms LengthGrowth.LongChords.Recovery.Material.Equation.projected
