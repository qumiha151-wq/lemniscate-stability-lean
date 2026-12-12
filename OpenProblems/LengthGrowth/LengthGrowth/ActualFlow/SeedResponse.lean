import LengthGrowth.ActualFlow.ScaleLength
import LengthGrowth.ActualFlow.SeedZero
import LengthGrowth.ActualFlow.SeedSmall

/-! Evaluate the exact source at the reference front. The controlled
equation now has an explicit right hand side on the moving domain. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching

open Edge Corrector

variable {a : Profile} {R η C K ρ D : ℝ} {w v : ℝ → ℝ} {g : Forcing}

def seedForce (a : Profile) (R η : ℝ) (t x : ℝ) : ℂ :=
  ((Real.exp (η*t) * scaleSource a (lengthAt R a.w t) 0 0 x : ℝ) : ℂ)

theorem seed_load (ha : Matching.Front a) (hw : 0 < a.w) :
    ∃ D : ℝ, 0 < D ∧ ∀ R : ℝ, 1 ≤ R → ∀ η : ℝ, η ≤ a.w/256 → ∃ g : Forcing,
      ‖g‖^2 ≤ D * Real.exp (-(1/64)*R) ∧ Reads g (seedForce a R η) := by
  obtain ⟨A,hA,ht⟩ := base_load ha hw
  refine ⟨A,hA,fun r hr e he => ?_⟩
  obtain ⟨f,hf,hd⟩ := ht r hr e he
  have hs (t : ℝ) : 1 ≤ lengthAt r a.w t :=
    hr.trans (le_add_of_nonneg_right (mul_nonneg hw.le (le_max_right _ _)))
  refine ⟨f,hf,?_⟩
  have eq : seedForce a r e = fun t x =>
      ((Real.exp (e*t) * baseForce a (lengthAt r a.w) t x : ℝ) : ℂ) := by
    funext t x
    rw [seedForce,seed_zero ha (hs t)]
  rwa [eq]

theorem Response.seed_equation (P : Response a R η C K ρ (truncated a R) w v)
    (hg : Reads g (seedForce a R η)) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂half, x < lengthAt R a.w t →
      (form a R t (shiftSpace a R η C w v (P.Y g) (P.z g) t)
        (shiftTime a R η C w v (P.Y g) (P.z g) t) x).re =
      Real.exp (η*t) * scaleSource a (lengthAt R a.w t) 0 0 x := by
  filter_upwards [P.equation g,hg] with t ht h
  filter_upwards [ht,h] with x hx he
  intro h₁
  rw [hx h₁,he]
  rfl

theorem Response.seed_bound (P : Response a R η C K ρ (truncated a R) w v)
    (hR : 1 ≤ R) (hK : 0 < K) (hD : 0 < D) (hg : smallForce R ρ g)
    (hb : ‖g‖^2 ≤ D * Real.exp (-(1/64)*R))
    (hp : |position R (truncated a R)| ≤ Real.exp (-(1/128)*R)) (t : ℝ) :
    ‖P.Y g‖ + ‖P.U g t‖ + ‖P.z g‖ / Real.sqrt R ≤
      2*K*(Real.sqrt D + 1) * Real.exp (-(1/128)*R) := by
  have hd : ‖g‖ ≤ Real.sqrt D * Real.exp (-(1/128)*R) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hD.le, ← Real.exp_nat_mul,
      show (2:ℕ) * (-(1/128)*R) = -(1/64)*R by push_cast; ring]
    exact hb
  have hr : 1 ≤ Real.sqrt R := Real.one_le_sqrt.mpr hR
  rw [mul_assoc (2*K),add_mul,one_mul]
  exact (P.bound g hg t).trans (mul_le_mul_of_nonneg_left (add_le_add hd
    ((div_le_self (abs_nonneg _) hr).trans hp)) (by positivity))


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.seed_load
#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.seed_equation
#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.seed_bound
