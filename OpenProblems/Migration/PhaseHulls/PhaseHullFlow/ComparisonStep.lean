import PhaseHullFlow.ComparisonJump

/-! # One-step relative estimate in physical time -/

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

theorem clock_span (w : Clock a b G D N) (i : s∈G) (j : t∈G) (v : s≤t) :
    t-s≤N t-N s := by
  have l := Ioo_subset_Icc_self (w.good i)
  have m := Ioo_subset_Icc_self (w.good j)
  have e := intervalIntegral.integral_mono_on v (f:=fun _ => (1:ℝ))
    intervalIntegrable_const (w.interval l m) (fun _ _ => w.pos _)
  rwa [intervalIntegral.integral_const,smul_eq_mul,mul_one,←w.inc _ l _ m] at e

theorem integrate (w : Clock a b G D N) (i : s∈G) (j : t∈G) (v : s<t)
    (k : Trace a b G f g l) (d : IntervalIntegrable J volume a b)
    (h : ∀ r∈G,r∈Icc s t → x-g r ≤ C*D r+J r+y) :
    (t-s)*x+f s-f t≤C*(N t-N s)+(∫ r in s..t,J r)+(t-s)*y := by
  have e := Ioo_subset_Icc_self (w.good i)
  have m := Ioo_subset_Icc_self (w.good j)
  have b₀ : uIcc s t ⊆ uIcc a b := by
    rw [uIcc_of_le w.span.le];exact uIcc_subset_Icc e m
  have a₀ := k.1.mono b₀
  have d₀ := d.mono_set b₀
  have u := (w.interval e m).const_mul C
  have r := intervalIntegral.integral_mono_ae_restrict v.le
    ((intervalIntegrable_const (c:=x)).sub a₀.intervalIntegrable_deriv)
    ((u.add d₀).add (intervalIntegrable_const (c:=y))) (by
      filter_upwards [ae_restrict_of_ae k.2.2,ae_restrict_of_ae w.full,
        ae_restrict_mem measurableSet_Icc] with z p n q
      have r : z∈Ioo a b := ⟨(w.good i).1.trans_le q.1,q.2.trans_lt (w.good j).2⟩
      simp only [(p r).deriv]
      exact h z (n r) q)
  rw [intervalIntegral.integral_sub intervalIntegrable_const a₀.intervalIntegrable_deriv,
    intervalIntegral.integral_add (u.add d₀) intervalIntegrable_const,
    intervalIntegral.integral_add u d₀,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul,
    a₀.integral_deriv_eq_sub,k.2.1 i,k.2.1 j,←w.inc _ e _ m] at r
  linarith only [r]
end Relative
end Angular

end

/-! ## An integrable allowance for freezing the coefficient -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
variable {S : ℝ → Slice P}

def paid (β α R : ℝ) (D : ℝ) (z : Slice P) (A : ℝ → ℝ) (w : ℝ) :=
  ∃ e : ℝ,(∀ x∈Icc (0:ℝ) P,|coeff β z x-A x|≤e) ∧ penalty R α*e^2*D≤w

def interest (P R α : ℝ) := 6*growth P R α*R^2+R
def smallTime (P R α ε : ℝ) := 288*growth P R α*R^3+2400/ε
def fine (P R α : ℝ) := 6*growth P R α*R+3*R

theorem budget_algebra {e₀ e₁ I₀ I₁ c₁ W B G δ L U : ℝ}
    (p : 0<G) (w : 0<R) (j : 1≤D₀) (i : 0<ε)
    (k : |L|≤U) (u : (288*G*R^3+2400/ε)*U≤η)
    (h : I₀-c₁ ≤ G*D₀*e₁+W)
    (v : I₁-I₀≤ε/δ^2*B+(2400/ε)*|L|)
    (l : e₁≤6*R^2*e₀+6*R*B+288*R^3*|L|) :
    I₁-c₁≤(6*G*R^2*e₀+6*G*R*B+η)*D₀+W+ε/δ^2*B := by
  have m := zero_lt_one.trans_le j
  have n := (mul_le_mul_of_nonneg_left k
    (show 0≤288*G*R^3+2400/ε by positivity)).trans u
  linarith only [h,v,mul_le_mul_of_nonneg_left l (mul_pos p m).le,
    mul_le_mul_of_nonneg_right n m.le,
    mul_le_mul_of_nonneg_left j (show 0≤2400/ε*|L| by positivity)]

theorem Track.account (run : Track a b β α Λ R G D N S X Y) (i : s∈G) (j : t∈G)
    (lens : Lens P R g F) (old : Lens P R f B) (med : Medium P α Λ A)
    (step : Step P (t-s) A f g q) (e : 0<ε)
    (small : smallTime P R α ε*(N t-N s)≤η)
    (m : v∈G) (l : v∈Icc s t) (y : paid β α R (D v) (S v) A (J v)) :
    impulse (S t) g F q-action (S v) β g F ≤
      (6*growth P R α*R^2*energy (S t) f B+6*growth P R α*R*gap P g f+η)*D v+
      J v+ε/(t-s)^2*gap P g f := by
  have clock := run.motion.clock
  have r : |N v-N t|≤N t-N s := by
    have k := Ioo_subset_Icc_self (clock.good m)
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
      (clock.mon k (Ioo_subset_Icc_self (clock.good j)) l.2))]
    exact sub_le_sub_left (clock.mon (Ioo_subset_Icc_self (clock.good i)) k l.1) _
  obtain ⟨_,h,u⟩ := y
  have z := (run.compare m lens med step h).trans (add_le_add le_rfl u)
  exact budget_algebra (growth_pos med.per (run.band _ i).pos med.pos)
    (run.band _ i).pos (clock.pos _) e r small z (run.shift m j step lens e)
    (run.three m j lens old)
end Relative
end Angular

end

/-! ## Cancellation of the impulse and the energy of the step -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
variable {S : ℝ → Slice P}

theorem sum_algebra {e₀ e₁ e₂ I₁ B Y G U D₁ D₂ : ℝ}
    (p : 0<G) (w : 0<R) (i : 0<ε) (j : 0<δ) (l : δ≤U) (r : U≤1) (z : 0≤B)
    (k : 0≤e₀) (k₁ : 0≤D₁) (c : (6*G*R+3*R)*δ≤ε)
    (h : δ*I₁+e₂-e₁≤(6*G*R^2*e₀+6*G*R*B+η)*U+Y+δ*(ε/δ^2*B))
    (v : e₁-e₀≤δ*I₁+3*R*B+δ*R*e₀) (m : D₂+(2/δ)*B≤D₁) :
    e₂+ε*D₂≤(1+(6*G*R^2+R)*U)*(e₀+ε*D₁)+η*U+Y := by
  have d : δ*(ε/δ^2*B)=ε/δ*B := by field_simp
  have q₁ : (6*G*R+3*R)*B ≤ ε/δ*B := mul_le_mul_of_nonneg_right
    ((le_div_iff₀ j).mpr c) z
  have q₂ := mul_le_mul_of_nonneg_left r (show 0≤6*G*R*B by positivity)
  have q₃ := mul_le_mul_of_nonneg_right l (mul_nonneg w.le k)
  have s := j.trans_le l
  have y : 0≤(6*G*R^2+R)*U*(ε*D₁) := by positivity
  rw [d] at h
  rw [show 2/δ=2*(1/δ) by ring] at m
  rw [show ε/δ=ε*(1/δ) by ring] at q₁ h
  linarith only [q₁,q₂,q₃,h,v,y,mul_le_mul_of_nonneg_left m i.le]

theorem Track.step_bound (run : Track a b β α Λ R G D N S X Y)
    (i : s∈G) (j : t∈G) (lens : Lens P R g F) (old : Lens P R f B)
    (med : Medium P α Λ A) (step : Step P (t-s) A f g q) (e : 0<ε)
    (small : smallTime P R α ε*(N t-N s)≤η)
    (close : fine P R α*(t-s)≤ε) (u : N t-N s≤1)
    (jump : ∀ x∈Icc (0:ℝ) P,|F x-B x|≤(t-s)*R)
    (d : IntervalIntegrable J volume a b)
    (y : ∀ v∈G,v∈Icc s t → paid β α R (D v) (S v) A (J v)) :
    energy (S s) g F+ε*dirichlet P A g ≤
      (1+interest P R α*(N t-N s))*(energy (S t) f B+ε*dirichlet P A f)+
        η*(N t-N s)+(∫ v in s..t,J v) := by
  have v := sub_pos.mp step.time
  obtain ⟨l,k⟩ := run.trace lens
  have a₀ := integrate run.motion.clock i j v k d
    (fun v m r => run.account i j lens old med step e small m r (y _ m r))
  have o := run.band t j
  exact sum_algebra (growth_pos med.per o.pos med.pos) o.pos e step.time
    (clock_span run.motion.clock i j v.le) u (gap_pos med.per g f) (energy_nn _ _ _)
    (med.nonnegative step.old) close a₀ (angular_jump o step lens old jump) (med.energy step)
end Relative
end Angular

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.integrate
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Track.account
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.Track.step_bound
