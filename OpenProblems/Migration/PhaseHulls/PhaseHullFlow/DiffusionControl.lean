import PhaseHullFlow.ComparisonClock

/-! # Uniform accuracy of the frozen medium at bounded-energy times -/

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

theorem speed_gap (z w : Slice P) : gap P (speed z) (speed w)≤distV z w := by
  apply intervalIntegral.integral_mono_on z.period.le
    (((speed_ac z).continuousOn.sub (speed_ac w).continuousOn).pow 2).intervalIntegrable
    (errV_ct z w).intervalIntegrable
  intro x _
  simp only [Pi.pow_apply,Pi.sub_apply,errV,ux,uy,tangent_val]
  exact rad_sq (speed_pos z x).le (speed_pos w x).le (z.unit x) (w.unit x)

theorem difference_deriv (p : 0<P) (a : Abs P f) (b : Abs P g)
    (i : Tested P d f) (j : Tested P k g) (u : 0<δ) :
    (∫ x in 0..P,|deriv (fun y => (f y-g y)^2) x|) ≤
      (1/δ)*gap P f g+2*δ*(d+k) := by
  have l : IntervalIntegrable (fun x => (f x-g x)^2) volume 0 P :=
    ((a.continuousOn.sub b.continuousOn).pow 2).intervalIntegrable
  have v := i.1.2.add j.1.2
  have m := intervalIntegral.integral_mono_ae_restrict p.le
    (ac_pow (a.fun_sub b) 2).intervalIntegrable_deriv.abs
    ((l.const_mul (1/δ)).add (v.const_mul (2*δ))) (by
      filter_upwards [ae_restrict_of_ae a.ae_differentiableAt,ae_restrict_of_ae b.ae_differentiableAt,
        ae_restrict_mem measurableSet_Icc] with x α β y
      rw [←uIcc_of_le p.le] at y
      simp only [((α y).hasDerivAt.fun_sub (β y).hasDerivAt |>.fun_pow 2).deriv]
      push_cast
      simp only [pow_one]
      apply (abs_le.mpr _)
      constructor <;> apply le_of_mul_le_mul_left _ u <;>
        simp only [mul_neg,mul_add,←mul_assoc δ (1/δ),mul_div_cancel₀ _ u.ne'] <;>
        linarith only [sq_nonneg (f x-g x-δ*(deriv f x-deriv g x)),
          sq_nonneg (f x-g x+δ*(deriv f x-deriv g x)),sq_nonneg (δ*(deriv f x+deriv g x))])
  rw [intervalIntegral.integral_add (l.const_mul _) (v.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add i.1.2 j.1.2] at m
  exact m.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add i.2 j.2) (by positivity)))
end Relative
end Angular

end

/-! ## Control of the radius on bounded-energy times -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
variable {S : ℝ → Slice P}

theorem Track.uniform_radius (run : Track a b β α Λ R G D N S X Y)
    (i : s∈G) (j : t∈G) (e : 0<δ) (m : D s ≤ 2*K) (l : D t ≤ 2*K)
    (u : x∈Icc 0 P) :
    (speed (S s) x-speed (S t) x)^2 ≤
      (1/P+1/δ)*96*|N s-N t|+16*δ*K := by
  have p := (S s).period
  have r := speed_ac (S s)
  have q := speed_ac (S t)
  have h := average_max p (ac_pow (r.fun_sub q) 2) u
  have k := difference_deriv p r q (run.size i).rad (run.size j).rad e
  have y := (speed_gap (S s) (S t)).trans (run.travel i j)
  change _ ≤ gap P (speed (S s)) (speed (S t))/P + _ at h
  rw [div_eq_mul_one_div] at h
  linarith only [h,k,mul_le_mul_of_nonneg_left m e.le,mul_le_mul_of_nonneg_left l e.le,
    mul_le_mul_of_nonneg_left y (show 0≤1/P+1/δ by positivity)]

theorem power_four (p : 0<r) (i : r≤s) : s^4-r^4 ≤ 4*s^3*(s-r) := by
  have h := p.trans_le i
  have v := sub_nonneg.mpr i
  linarith only [mul_nonneg (sq_nonneg (s-r)) (show 0≤3*s^2+2*r*s+r^2 by positivity)]

theorem scaled (z : Slice P) (x β : ℝ) : coeff β z x*speed z x^4=3*β := by
  have := z.positive x
  unfold coeff speed;field_simp
end Relative
end Angular

end

/-! ## From the radius to the diffusion coefficient -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
variable {S : ℝ → Slice P}

theorem change_left (p : 0<r) (i : r≤s) (m : 1≤R*s) (j : 0<a) (_k : 0<b)
    (y : a≤Λ) (v : a*r^4=b*s^4) : |a-b|≤4*Λ*R*|r-s| := by
  have h := p.trans_le i
  have w : b≤a := by
    apply le_of_mul_le_mul_right _ (show 0<s^4 by positivity)
    rw [←v]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le i 4) j.le
  rw [abs_of_nonneg (sub_nonneg.mpr w),abs_sub_comm r s,abs_of_nonneg (sub_nonneg.mpr i)]
  apply le_of_mul_le_mul_right _ (show 0<s^4 by positivity)
  have z := mul_nonneg (show 0≤4*s^3 by positivity) (sub_nonneg.mpr i)
  have l := mul_le_mul_of_nonneg_right (show a≤Λ*(R*s) from
    y.trans (le_mul_of_one_le_right (j.trans_le y).le m)) z
  linarith only [v,l,mul_le_mul_of_nonneg_left (power_four p i) j.le]

theorem coeff_shift (u : Band z β α Λ R) (v : Band z₁ β α Λ R) (i : x∈Icc 0 P) :
    |coeff β z x-coeff β z₁ x|≤4*Λ*R*|speed z x-speed z₁ x| := by
  have h := (scaled z x β).trans (scaled z₁ x β).symm
  have j := u.medium.nz i
  have k := v.medium.nz i
  rcases le_total (speed z x) (speed z₁ x) with m|m
  · exact change_left (speed_pos _ _) m (v.low x i) j k (u.medium.band _ i).2 h
  rw [abs_sub_comm,abs_sub_comm (speed z x)]
  exact change_left (speed_pos _ _) m (u.low x i) k j (v.medium.band _ i).2 h.symm
end Relative
end Angular

end

/-! ## A uniform physical time scale on regular slices -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
variable {S : ℝ → Slice P}

theorem short_clock (w : Clock a b G D N) (u : 0<ε) :
    ∃ h>0,∀ s∈G,∀ t∈G,|s-t|≤h → |N s-N t|≤ε := by
  have c := w.ac.continuousOn
  rw [uIcc_of_le w.span.le] at c
  obtain ⟨d,z,l⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous c) ε u
  refine ⟨d/2,by positivity,fun s i t j v => ?_⟩
  have m := l s (Ioo_subset_Icc_self (w.good i)) t (Ioo_subset_Icc_self (w.good j))
  rw [Real.dist_eq,Real.dist_eq] at m
  exact (m (by linarith only [v,z])).le

theorem Track.close_rad (run : Track a b β α Λ R G D N S X Y)
    (m : 0<K) (u : 0<ε) :
    ∃ h>0,∀ s∈G,∀ t∈G,D s≤2*K → D t≤2*K → |s-t|≤h →
      ∀ x∈Icc (0:ℝ) P,|speed (S s) x-speed (S t) x|≤ε := by
  have p := (S 0).period
  let δ := ε^2/(32*K)
  have e : 0<δ := by unfold δ;positivity
  let A := (1/P+1/δ)*96
  have a₁ : 0<A := by unfold A;positivity
  obtain ⟨h,z,r⟩ := short_clock run.motion.clock (show 0<ε^2/2/A by positivity)
  refine ⟨h,z,fun s i t j d k y x l => ?_⟩
  have v := (le_div_iff₀ a₁).mp (r _ i _ j y)
  have q : 16*δ*K=ε^2/2 := by unfold δ;field_simp;norm_num
  apply (sq_le_sq₀ (abs_nonneg _) u.le).mp
  rw [sq_abs]
  exact (run.uniform_radius i j e d k l).trans (by unfold A at v;linarith only [v,q])

theorem Track.close_coeff (run : Track a b β α Λ R G D N S X Y)
    (i : t∈G) (m : 0<K) (u : 0<ε) :
    ∃ h>0,∀ s∈G,∀ t∈G,D s≤2*K → D t≤2*K → |s-t|≤h →
      ∀ x∈Icc (0:ℝ) P,|coeff β (S s) x-coeff β (S t) x|≤ε := by
  have w := run.band t i
  have a := w.medium
  have z := left_mem_Icc.mpr a.per.le
  have b := (a.nz z).trans_le (a.band _ z).2
  have k := w.pos
  have p : 0<4*Λ*R := by positivity
  obtain ⟨h,l,v⟩ := run.close_rad m (div_pos u p)
  refine ⟨h,l,fun s j y r d e q x n => (coeff_shift (run.band _ j) (run.band _ r) n).trans ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ p).mp (v s j y r d e q x n)
end Relative
end Angular

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.speed_gap
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.difference_deriv
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Track.uniform_radius
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.coeff_shift
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Track.close_coeff
