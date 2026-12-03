import LengthGrowth.ActualFlow.PhysicalIndexUpperBound
import LengthGrowth.ActualFlow.NormalizedProduct

noncomputable section
open Set MeasureTheory
namespace LengthGrowth.ActualFlow
open RectangularSpectrum

private theorem exp_power {x : ℝ} (hx : 0≤x) (m : ℕ) (r : ℝ) :
    (x^m)^r=x^((m:ℝ)*r) := by rw [←Real.rpow_natCast,←Real.rpow_mul hx]

theorem record_index_budget {L E D : ℝ} (l : 0≤L) (e : 0≤E) (d : 0≤D)
    (low : L^5*D≤2*(E*L)^3) :
    2+2*(L^(1/2:ℝ)*(8192*(2*E))^(1/2:ℝ))+
      2*(L^(5/6:ℝ)*(8192*D)^(1/6:ℝ))≤2+267*Real.sqrt (E*L) := by
  let U:=E*L
  have u : 0≤U:=mul_nonneg e l
  have first : L^(1/2:ℝ)*(8192*(2*E))^(1/2:ℝ)=128*Real.sqrt U := by
    rw [←Real.mul_rpow l (by positivity),show L*(8192*(2*E))=16384*U by dsimp [U];ring,
      Real.mul_rpow (by norm_num) u,←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow]
    rw [show Real.sqrt 16384=(128:ℝ) by
      rw [show (16384:ℝ)=128^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤128)]]
  have six : (16384:ℝ)^(1/6:ℝ)≤11/2 := by
    calc _ ≤ ((11/2:ℝ)^6)^(1/6:ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
         _ = _ := by rw [exp_power (by norm_num)];norm_num
  have second : L^(5/6:ℝ)*(8192*D)^(1/6:ℝ)≤(11/2)*Real.sqrt U := by
    rw [show L^(5/6:ℝ)=(L^5)^(1/6:ℝ) by rw [exp_power l];norm_num,
      ←Real.mul_rpow (pow_nonneg l 5) (by positivity)]
    calc _ ≤ (16384*U^3)^(1/6:ℝ) := Real.rpow_le_rpow (by positivity)
              (by change _ ≤ 16384*(E*L)^3;linarith only [low]) (by norm_num)
         _ = (16384:ℝ)^(1/6:ℝ)*Real.sqrt U := by
              rw [Real.mul_rpow (by norm_num) (pow_nonneg u 3),exp_power u,Real.sqrt_eq_rpow]
              norm_num
         _ ≤ _ := mul_le_mul_of_nonneg_right six (Real.sqrt_nonneg _)
  rw [first]
  change _ ≤ 2+267*Real.sqrt U
  linarith only [second]

namespace ForwardImmersion

/-- For the actual physical free flow, at any positive time with
nondecreasing length-energy product, every negative family has the stated dimension bound. -/
theorem normal_index_at_increasing_product {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : ForwardImmersion) (flow : c.IsNormalFEF) {t : ℝ} (ht : 0<t)
    (inc : 0≤deriv c.normalizedProduct t) (v j : V →ₗ[ℝ] (ℝ → ℝ)) (q : V → ℝ → ℝ)
    (dv : ∀w s,HasDerivAt (v w) (j w s) s) (dj : ∀w s,HasDerivAt (j w) (q w s) s)
    (cq : ∀w,Continuous (q w)) (pv : ∀w,Function.Periodic (v w) (c.length t))
    (pj : ∀w,Function.Periodic (j w) (c.length t))
    (neg : ∀w:V,w≠0 → (∫s in 0..c.length t,
      graphHessianAt (c.regularPositionAt ht.le).closedFrenetCurve (v w) s)<0) :
    (Module.finrank ℝ V:ℝ)≤2+267*Real.sqrt (c.normalizedProduct t) := by
  let a:=c.regularPositionAt ht.le
  have h:=closed_graph_negative_rank a.closedFrenetCurve v j q dv dj cq pv pj neg
  have en : a.closedFrenetCurve.energy=c.energy t:=a.closedFrenetCurve_energy
  have diss : a.closedFrenetCurve.dissipation=c.dissipation t:=a.closedFrenetCurve_dissipation
  have per : a.closedFrenetCurve.period=c.length t:=rfl
  rw [en,diss,per] at h
  rw [(c.normalizedProduct_hasDerivAt_normal flow ht).deriv] at inc
  have low:=record_dissipation_cube (c.length_pos ht.le) (c.energy_nonneg t) (c.dissipation_nonneg t)
    (sub_nonneg.mp inc) (c.lengthRate_sq_le ht.le)
  exact h.trans (record_index_budget (c.length_nonneg t) (c.energy_nonneg t) (c.dissipation_nonneg t) low)

end ForwardImmersion

namespace RectangularSpectrum

/-- Dimensions realized by smooth real periodic normal test fields with strictly
negative graph Hessian on all nonzero linear combinations. -/
def NegativeDimension (c : ClosedFrenetCurve) (n : ℕ) : Prop :=
  ∃v j : (Fin n → ℝ) →ₗ[ℝ] (ℝ → ℝ),∃q : (Fin n → ℝ) → ℝ → ℝ,
    (∀w,ContDiff ℝ ⊤ (v w)) ∧ (∀w t,HasDerivAt (v w) (j w t) t) ∧
    (∀w t,HasDerivAt (j w) (q w t) t) ∧ (∀w,Continuous (q w)) ∧
    (∀w,Function.Periodic (v w) c.period) ∧ (∀w,Function.Periodic (j w) c.period) ∧
    (∀w,w≠0 → (∫t in 0..c.period,graphHessianAt c (v w) t)<0)

def graphIndex (c : ClosedFrenetCurve) : ℝ :=
  sSup (insert 0 {r : ℝ | ∃n : ℕ,r=(n:ℝ) ∧ NegativeDimension c n})

theorem graphIndex_le_of_negative_dimensions (c : ClosedFrenetCurve) {B : ℝ}
    (b0 : 0≤B) (bound : ∀n : ℕ,NegativeDimension c n → (n:ℝ)≤B) : graphIndex c≤B := by
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  intro r hr
  rcases hr with rfl|⟨n,rfl,hn⟩
  · exact b0
  · exact bound n hn

theorem graphIndex_slice_bound (c : ClosedFrenetCurve) :
    graphIndex c ≤ 2 + 2*(c.period^(1/2:ℝ)*(8192*(2*c.energy))^(1/2:ℝ))
      +2*(c.period^(5/6:ℝ)*(8192*c.dissipation)^(1/6:ℝ)) := by
  have e : 0≤c.energy := div_nonneg
    (intervalIntegral.integral_nonneg_of_forall c.period_pos.le (fun s=>sq_nonneg (c.curvature s))) (by norm_num)
  have d : 0≤c.dissipation:=intervalIntegral.integral_nonneg_of_forall c.period_pos.le (fun s=>sq_nonneg _)
  have l:=c.period_pos
  apply graphIndex_le_of_negative_dimensions c (by positivity)
  rintro n ⟨v,j,q,_,dv,dj,cq,pv,pj,neg⟩
  simpa [Module.finrank_pi] using closed_graph_negative_rank c v j q dv dj cq pv pj neg

end RectangularSpectrum

namespace ForwardImmersion

theorem graphIndex_at_increasing_product
    (c : ForwardImmersion) (flow : c.IsNormalFEF) {t : ℝ} (ht : 0<t)
    (inc : 0≤deriv c.normalizedProduct t) :
    graphIndex (c.regularPositionAt ht.le).closedFrenetCurve≤2+267*Real.sqrt (c.normalizedProduct t) := by
  apply graphIndex_le_of_negative_dimensions _ (by positivity)
  rintro n ⟨v,j,q,_,dv,dj,cq,pv,pj,neg⟩
  simpa [Module.finrank_pi] using c.normal_index_at_increasing_product flow ht inc v j q dv dj cq pv pj neg

end ForwardImmersion
end LengthGrowth.ActualFlow
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.normal_index_at_increasing_product
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.graphIndex_slice_bound
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.graphIndex_at_increasing_product
