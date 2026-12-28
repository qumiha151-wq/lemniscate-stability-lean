import PhaseHullFlow.ComparisonStep

/-! # Integrating factor and subdivision at regular times -/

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

structure Allowance (a b : ℝ) (J : ℝ → ℝ) : Prop where
  nn : ∀ t,0≤J t
  int : IntervalIntegrable J volume a b

def mark (a b C η : ℝ) (N J : ℝ → ℝ) (t v : ℝ) :=
  exp (C*N t)*v + exp (C*N b)*(η*N t+(∫ x in a..t,J x))

theorem Allowance.piece (p : Allowance a b J) (h : a<b) (i : s∈Icc a b) (j : t∈Icc a b) :
    IntervalIntegrable J volume s t := by
  apply p.int.mono_set
  rw [uIcc_of_le h.le];exact uIcc_subset_Icc i j

theorem Allowance.merge (w : Clock a b G D N) (p : Allowance a b J)
    (v : 0<C) (e : 0<η) (i : s∈G) (j : t∈G) (k : s≤t)
    (l : 0≤y) (r : x≤(1+C*(N t-N s))*y+η*(N t-N s)+(∫ z in s..t,J z)) :
    mark a b C η N J s x ≤ mark a b C η N J t y := by
  have a₀ := left_mem_Icc.mpr w.span.le
  have j₁ := Ioo_subset_Icc_self (w.good j)
  have i₁ := Ioo_subset_Icc_self (w.good i)
  have c := w.mon i₁ j₁ k
  have o := w.mon i₁ (right_mem_Icc.mpr w.span.le) i₁.2
  have b₁ := mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left o v.le))
    (add_nonneg (mul_nonneg e.le (sub_nonneg.mpr c))
      (intervalIntegral.integral_nonneg (μ:=volume) k (f:=J) (fun _ _ => p.nn _)))
  have z : exp (C*N s)*(1+C*(N t-N s))≤exp (C*N t) := by
    refine (mul_le_mul_of_nonneg_left ((add_comm _ _).trans_le
      (Real.add_one_le_exp (C*(N t-N s)))) (exp_pos (C*N s)).le).trans ?_
    rw [←exp_add,show C*N s+C*(N t-N s)=C*N t by ring]
  unfold Relative.mark
  have g := intervalIntegral.integral_add_adjacent_intervals (p.piece w.span a₀ i₁)
    (p.piece w.span i₁ j₁)
  rw [←g]
  linarith only [mul_le_mul_of_nonneg_left r (exp_pos (C*N s)).le,
    mul_le_mul_of_nonneg_right z l,b₁]
end Relative
end Angular

end

/-! ## Endpoint bounds for the weighted error -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
variable {S : ℝ → Slice P}

theorem clock_zero (w : Clock a b G D N) : N a=0 := by rw [w.primitive];simp

theorem clock_pos (w : Clock a b G D N) (j : t∈Icc a b) : 0≤N t :=
  (clock_zero w).symm.trans_le (w.mon (left_mem_Icc.mpr w.span.le) j j.1)

theorem Allowance.lower (p : Allowance a b J) (w : Clock a b G D N) (j : t∈G)
    (v : 0<C) (e : 0<η) (i : 0≤x) : x ≤ mark a b C η N J t x := by
  have u := (w.good j).1
  have c := clock_pos w (Ioo_subset_Icc_self (w.good j))
  unfold mark
  have l := intervalIntegral.integral_nonneg (μ:=volume) (f:=J) u.le (fun _ _ => p.nn _)
  exact (le_mul_of_one_le_left i (one_le_exp_iff.mpr (mul_nonneg v.le c))).trans
    (le_add_of_nonneg_right (by positivity))

theorem Allowance.upper (p : Allowance a b J) (w : Clock a b G D N) (j : t∈G)
    (e : 0<η) (C : ℝ) :
    mark a b C η N J t 0 ≤ exp (C*N b)*(η*N b+(∫ x in a..b,J x)) := by
  have m := Ioo_subset_Icc_self (w.good j)
  have c := w.mon m (right_mem_Icc.mpr w.span.le) m.2
  rw [mark,mul_zero,zero_add]
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left c e.le)
    ?_) (exp_pos _).le
  exact intervalIntegral.integral_mono_interval le_rfl m.1 m.2
    (Eventually.of_forall (fun x => p.nn x)) p.int

theorem interest_pos (p : 0<P) (w : 0<R) (v : 0<α) : 0< interest P R α := by
  have h := growth_pos p w v
  unfold interest;positivity

theorem fine_pos (p : 0<P) (w : 0<R) (v : 0<α) : 0<fine P R α := by
  have h := growth_pos p w v
  unfold fine;positivity

theorem smallTime_pos (p : 0<P) (w : 0<R) (v : 0<α) (e : 0<ε) :
    0<smallTime P R α ε := by
  have h := growth_pos p w v
  unfold smallTime;positivity
end Relative
end Angular

end

/-! ## Subdivision using only regular physical times -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
variable {S : ℝ → Slice P}

theorem across (w : Clock a b G D N) (i : s∈G) (j : t∈G) (y : s≤t)
    (R₀ : ℝ → Prop) (base : R₀ t) (e : 0<h)
    (step : ∀ u∈G,∀ v∈G,s≤u → v≤t → u<v → v-u≤h → R₀ v → R₀ u) :
    R₀ s := by
  obtain ⟨n,l⟩ := exists_nat_gt ((t-s)/(h/3))
  have d := (div_lt_iff₀ (by positivity : 0<h/3)).mp l
  suffices ∀ n : ℕ,∀ v∈G,s≤v → v≤t → v-s≤n*(h/3) → R₀ v → R₀ s from
    this n t j y le_rfl d.le base
  intro m
  induction m with
  | zero =>
    intro v _ u _ k z
    have r : v=s := by push_cast at k;linarith only [k,u]
    rwa [←r]
  | succ m ih =>
    intro v k o q r z
    rcases o.eq_or_lt with l|l
    · rwa [l]
    by_cases b₀ : v-s≤h
    · exact step s i v k le_rfl q l b₀ z
    have c := w.good i
    have a := w.good k
    obtain ⟨u,f,⟨g₁,g₂⟩,_⟩ := w.pick
      (x:=v-2*(h/3)) (y:=v-h/3)
      ⟨by linarith only [c.1,b₀,e],by linarith only [e,a.2]⟩
      ⟨by linarith only [c.1,b₀,e],by linarith only [e,a.2]⟩ (by linarith only [e])
    have x : s≤u := by linarith only [g₁,b₀,e]
    have y : u<v := by linarith only [g₂,e]
    exact ih u f x (y.le.trans q) (by push_cast at r;linarith only [g₂,r])
      (step u f v k x q y (by linarith only [g₁,e]) z)
end Relative
end Angular

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Allowance.merge
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Allowance.lower
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Allowance.upper
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.across
