import PhaseHullFlow.DiffusionControl

/-! # An arbitrarily small integrated allowance for freezing the medium -/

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
variable {S : ℝ → Slice P}

def excess (D : ℝ → ℝ) (K : ℝ) := fun t => max 0 (D t-K)

theorem excess_nn (D : ℝ → ℝ) (K t : ℝ) : 0≤excess D K t := le_max_left _ _

theorem excess_int (w : Clock a b G D N) (m : 0<K) :
    IntervalIntegrable (excess D K) volume a b := by
  have z := w.finite.def'.aestronglyMeasurable
  apply w.finite.mono_fun' (aestronglyMeasurable_const.sup (z.sub aestronglyMeasurable_const))
  refine Eventually.of_forall (fun t => ?_)
  change ‖excess D K t‖ ≤ D t
  rw [Real.norm_eq_abs,abs_of_nonneg (excess_nn _ _ _)]
  exact max_le (zero_le_one.trans (w.pos _)) (sub_le_self _ m.le)

theorem excess_small (w : Clock a b G D N) :
    Tendsto (fun K => ∫ t in a..b,excess D K t) atTop (𝓝 0) := by
  have e := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (f:=fun _ => (0:ℝ)) (F:=excess D) (l:=atTop) D
    ((eventually_gt_atTop 0).mono fun K m => (excess_int w m).def'.aestronglyMeasurable)
    ((eventually_gt_atTop 0).mono fun K m => Eventually.of_forall fun t _ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (excess_nn _ _ _)]
      exact max_le (zero_le_one.trans (w.pos _)) (sub_le_self _ m.le))
    w.finite (Eventually.of_forall fun t _ => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (D t)] with K i
      exact (max_eq_left (sub_nonpos.mpr i)).symm)
  rwa [intervalIntegral.integral_zero] at e
end Relative
end Angular

end

/-! ## A global error budget of arbitrarily small integral -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
variable {S : ℝ → Slice P}

def reserve (D : ℝ → ℝ) (L K : ℝ) := fun t => K⁻¹*D t + L*excess D K t

theorem reserve_good (w : Clock a b G D N) (z : 0<L) (k : 0<K) :
    Allowance a b (reserve D L K) := by
  refine ⟨fun t => add_nonneg (mul_nonneg (by positivity) (zero_le_one.trans (w.pos t)))
    (mul_nonneg z.le (excess_nn _ _ _)),?_⟩
  exact (w.finite.const_mul _).add ((excess_int w k).const_mul _)

theorem reserve_small (w : Clock a b G D N) (L C : ℝ) (i : 0<ε) :
    ∃ K>0,exp (C*N b)*(K⁻¹*N b+(∫ t in a..b,reserve D L K t))<ε := by
  have v := (((tendsto_inv_atTop_zero.mul_const (N b)).add
    ((tendsto_inv_atTop_zero.mul_const (∫ x in a..b,D x)).add
      ((excess_small w).const_mul L))).const_mul (exp (C*N b)))
  simp only [zero_mul,mul_zero,add_zero] at v
  obtain ⟨K,k,h⟩ := ((eventually_gt_atTop (0:ℝ)).and (v.eventually (gt_mem_nhds i))).exists
  refine ⟨K,k,?_⟩
  unfold reserve
  rw [intervalIntegral.integral_add (w.finite.const_mul _) ((excess_int w k).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  exact h

theorem penalty_pos (r : 0<R) (u : 0<α) : 0<penalty R α := by unfold penalty;positivity

theorem cash_high (w : Band z β α Λ R) (med : Medium P α Λ A) (l : 0≤D₀)
    (y : 2*K<D₀) (m : 0<K) :
    paid β α R D₀ z A (K⁻¹*D₀+2*penalty R α*Λ^2*max 0 (D₀-K)) := by
  have a₀ := penalty_pos w.pos med.pos
  refine ⟨Λ,fun x i => ?_,?_⟩
  · have u := w.medium.band x i
    have v := med.band x i
    rw [abs_le]
    constructor <;> linarith only [med.pos,u.1,u.2,v.1,v.2]
  have v : D₀≤2*max 0 (D₀-K) := by linarith only [y,le_max_right (0:ℝ) (D₀-K)]
  linarith only [mul_le_mul_of_nonneg_left v (mul_nonneg a₀.le (sq_nonneg Λ)),
    mul_nonneg (inv_pos.mpr m).le l]
end Relative
end Angular

end

/-! ## A constant-in-time coefficient on each sufficiently short block -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
variable {S : ℝ → Slice P}

def Frozen (P β α Λ R : ℝ) (G : Set ℝ) (D J : ℝ → ℝ) (S : ℝ → Slice P)
    (s t : ℝ) (A : ℝ → ℝ) :=
  Medium P α Λ A ∧ ∀ v∈G,v∈Icc s t → paid β α R (D v) (S v) A (J v)

def provision (D : ℝ → ℝ) (R α Λ K : ℝ) := reserve D (2*penalty R α*Λ^2) K

theorem Track.freeze (run : Track a b β α Λ R G D N S X Y) (z : v∈G) (k : 0<K) :
    ∃ h>0,∀ s∈G,∀ t∈G,t-s≤h →
      ∃ A,Frozen P β α Λ R G D (provision D R α Λ K) S s t A := by
  have p := run.band v z
  have m := penalty_pos p.pos p.medium.pos
  let e := √(K⁻¹/penalty R α)
  have u : 0<e := by unfold e;positivity
  obtain ⟨h,i,l⟩ := run.close_coeff z k u
  refine ⟨h,i,?_⟩
  intro s j t _ y
  have g (x) (a : x∈G) : 0≤D x := zero_le_one.trans (run.motion.clock.pos x)
  by_cases q : ∃ x∈G,x∈Icc s t ∧ D x≤2*K
  · obtain ⟨x,a,c,d⟩ := q
    have w := (run.band x a).medium
    refine ⟨_,w,?_⟩
    intro r b f
    rcases le_or_gt (D r) (2*K) with n|n
    · have y₁ : |r-x|≤h := by
        rw [abs_le];constructor <;> linarith only [c.1,c.2,f.1,f.2,y]
      refine ⟨e,l r b x a n d y₁,?_⟩
      have e₁ : penalty R α*e^2=K⁻¹ := by
        rw [show e^2=K⁻¹/penalty R α from Real.sq_sqrt (by positivity),mul_div_cancel₀ _ m.ne']
      rw [e₁]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (excess_nn _ _ _))
    exact cash_high (run.band _ b) w (g _ b) n k
  refine ⟨_,(run.band s j).medium,fun x f c => cash_high (run.band _ f)
    (run.band _ j).medium (g _ f) (lt_of_not_ge fun r => q ⟨x,f,c,r⟩) k⟩
end Relative
end Angular

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.excess_small
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.reserve_small
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Track.freeze
