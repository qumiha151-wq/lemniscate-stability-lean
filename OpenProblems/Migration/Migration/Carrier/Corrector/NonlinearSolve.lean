import Migration.Carrier.Corrector.DampingWeights

/-! # A nonlinear fourth-order correction by contraction in the forcing field -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Corrector

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

open Evolution Frequency LongPeriod CellFourier
variable {l : a ≤ b} {α V : Wiener.Field a b} {R : BaseJet a b} {T : Action a b}

variable (o : LinearSolve l N j L μ α T B) (h : 0 ≤ μ) (s : 1 ≤ L)
  (p : Cap N j f M) (q : Cap N j g M) (d : Cap N j (f-g) D)


def update (R : BaseJet a b) (u : Wiener.Field a b) : BaseJet a b :=
  ⟨R.z+jet 1 u,R.z₂+jet 2 u,R.z₃+jet 3 u,R.z₄+jet 4 u,R.tangent,R.penalty⟩

def scaleLoss (a b μ B M : ℝ) := swell a b μ * (B*M)

theorem update_zero (R : BaseJet a b) : update R 0 = R := by
  have h (i : ℕ) : jet i (0 : Wiener.Field a b) = 0 := by
    funext y
    change iteratedDeriv i (0 : ℝ → ℂ) y.2 = 0
    simp
  simp [update,h]

include o p
include h s in
theorem adjusted_near (R : BaseJet a b) (m : scaleLoss a b μ B M ≤ δ) :
    Near N j R (update R (adjusted μ T f)) δ := by
  have k (i : ℕ) (t : i ≤ 4) := (adjusted_bound o h s p t).enlarge m
  constructor <;> simp only [update,add_sub_cancel_left]
  · exact k 1 (by decide)
  · exact k 2 (by decide)
  · exact k 3 (by decide)
  exact k 4 (by decide)

include q d
theorem principal_difference (R : BaseJet a b) :
    Cap N j (factor (-μ)*((update R (adjusted μ T f)).z₄ -
      (update R (adjusted μ T g)).z₄)) (B*D) := by
  have t := o.difference p q d 4 le_rfl
  rw [gain_top,one_mul] at t
  simp only [update,add_sub_add_left_eq_sub,weighted_jet o p q le_rfl]
  exact t

include s in
theorem adjusted_distance (R : BaseJet a b) :
    Distance N j (factor (-μ)) (update R (adjusted μ T f))
      (update R (adjusted μ T g)) (L⁻¹*(B*D)) := by
  have z (i) (t : i ≤ 3) :
      Cap N j (factor (-μ)*(jet i (adjusted μ T f)-jet i (adjusted μ T g)))
        (L⁻¹*(B*D)) := by
    rw [weighted_jet o p q (by omega)]
    exact (o.difference p q d).lower s t
  constructor <;> simp only [update,add_sub_add_left_eq_sub]
  · exact z 1 (by decide)
  · exact z 2 (by decide)
  exact z 3 (by decide)

end

/-! ## Exact cancellation at an arbitrary fixed point of the forcing -/

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

open Evolution Frequency LongPeriod CellFourier
variable {l : a ≤ b} {α V : Wiener.Field a b} {R : BaseJet a b} {T : Action a b}

variable (o : LinearSolve l N j L μ α T B) (h : 0 ≤ μ) (s : 1 ≤ L)
  (p : Cap N j f M) (q : Cap N j g M) (d : Cap N j (f-g) D)


def original (V : Wiener.Field a b) (R : BaseJet a b) :=
  V + coeff R * R.z₄ + lower R

def forcing (μ : ℝ) (α V : Wiener.Field a b) (R : BaseJet a b) (T : Action a b) :
    Action a b := fun f =>
  -(factor (-μ)*(V+α*R.z₄+remainderTerm α (update R (adjusted μ T f))))

theorem original_eq (V α : Wiener.Field a b) (R : BaseJet a b) :
    original V R = V+α*R.z₄+remainderTerm α R := by
  unfold original remainderTerm; ring

theorem forcing_difference (p q : Wiener.Field a b) :
    forcing μ α V R T p - forcing μ α V R T q =
      -(factor (-μ)*(remainderTerm α (update R (adjusted μ T p)) -
        remainderTerm α (update R (adjusted μ T q)))) := by
  unfold forcing; ring

include o
theorem adjusted_zero : adjusted μ T 0 = 0 := by
  have x := o.bound (Wiener.Bound.zero N j _) 0 (by decide)
  rw [zero_jet,mul_zero,mul_zero] at x
  have e : T 0 = 0 := funext fun y => norm_le_zero_iff.mp (x.point y)
  rw [adjusted,e,mul_zero]

include h in
theorem initial_price (z : Cap N j (original V R) M) :
    Cap N j (forcing μ α V R T 0) M := by
  unfold forcing
  rw [adjusted_zero o,update_zero,← original_eq]
  exact ((weight_bound N j h).mul z).neg.enlarge (one_mul _).le

include p
theorem fixed_equation (e : forcing μ α V R T f = f) :
    Time l (adjusted μ T f) (-original V (update R (adjusted μ T f))) := by
  have r := adjusted_time o p
  convert r using 1
  have t : factor μ*f =
      -(V+α*R.z₄+remainderTerm α (update R (adjusted μ T f))) := by
    nth_rw 1 [← e]
    rw [forcing,mul_neg,← mul_assoc,mul_comm (factor μ),factor_mul,one_mul]
  rw [t,original_eq _ α]
  simp only [update]
  ring

end

/-! ## A radius depending on the slab, with the damping chosen independently -/

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

open Evolution Frequency LongPeriod CellFourier
variable {l : a ≤ b} {α V : Wiener.Field a b} {R : BaseJet a b} {T : Action a b}

variable (o : LinearSolve l N j L μ α T B) (h : 0 ≤ μ) (s : 1 ≤ L)
  (p : Cap N j f M) (q : Cap N j g M) (d : Cap N j (f-g) D)


structure Margin (K A B L δ : ℝ) : Prop where
  one : δ ≤ 1
  inverse : K*δ ≤ 1/2
  top : (A*δ+δ)*B ≤ 1/4
  low : A*(K+2)*B*L⁻¹ ≤ 1/4

variable (z : Bounded N j R K) (n : 0 < N) (r : StablePrices (inputSize K) A)
   (y : Margin K A B L δ) (e : Cap N j (coeff R-α) δ)
   (m : scaleLoss a b μ B M ≤ δ)

theorem choose_margin {R : ℝ} (k : 0 ≤ K) (a : 0 ≤ A) (b : 0 ≤ B) (p : 1 ≤ R) :
    ∃ L δ, R ≤ L ∧ 0 < δ ∧ Margin K A B L δ := by
  let L := R+4*(A*(K+2)*B)
  have h : R ≤ L := le_add_of_nonneg_right (by positivity)
  have t : 0 < L := zero_lt_one.trans_le (p.trans h)
  let C := 1+2*K+4*((A+1)*B)
  have c : 1 ≤ C := by unfold C; nlinarith [mul_nonneg (by linarith : 0 ≤ A+1) b]
  have g := zero_lt_one.trans_le c
  refine ⟨L,C⁻¹,h,inv_pos.mpr g,inv_le_one_of_one_le₀ c,?_,?_,?_⟩
  · rw [← div_eq_mul_inv,div_le_iff₀ g]
    unfold C
    nlinarith
  · rw [show (A*C⁻¹+C⁻¹)*B = (A+1)*B/C by rw [div_eq_mul_inv]; ring,div_le_iff₀ g]
    unfold C
    linarith
  rw [← div_eq_mul_inv,div_le_iff₀ t]
  unfold L
  linarith

include o h s z n r y e m
theorem forcing_contracts (V : Wiener.Field a b) :
    Contracts N j (forcing μ α V R T) M := by
  intro f g D p q t
  rw [forcing_difference]
  have d := nonlinear_difference z (adjusted_near o h s p R m) (adjusted_near o h s q R m)
    y.one y.inverse n (adjusted_distance o s p q t R) r e (factor_star _)
      (principal_difference o p q t R)
  refine d.neg.enlarge ?_
  have u := mul_le_mul_of_nonneg_right y.top t.nn
  have v := mul_le_mul_of_nonneg_right y.low t.nn
  linarith

end

/-! ## Solving the nonlinear vector equation from the measured data -/

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

open Evolution Frequency LongPeriod CellFourier
variable {l : a ≤ b} {α V : Wiener.Field a b} {R : BaseJet a b} {T : Action a b}

variable (o : LinearSolve l N j L μ α T B) (h : 0 ≤ μ) (s : 1 ≤ L)
  (p : Cap N j f M) (q : Cap N j g M) (d : Cap N j (f-g) D)


variable (z : Bounded N j R K) (n : 0 < N) (r : StablePrices (inputSize K) A)
   (y : Margin K A B L δ) (e : Cap N j (coeff R-α) δ)
   (m : scaleLoss a b μ B M ≤ δ)

structure Correction (l : a ≤ b) (N : ℤ) (j : ℕ) (R : BaseJet a b)
    (V u : Wiener.Field a b) (M : ℝ) : Prop where
  regular : Classical 4 u
  bounds : ∀ i ≤ 4, Cap N j (jet i u) M
  start : Vanishes l u
  positive : ∀ p, (update R u).z p ≠ 0
  equation : Time l u (-original V (update R u))

include o h s z n r y e m
theorem solve_correction (v : Cap N j (original V R) (M/2)) :
    ∃ u, Correction l N j R V u (scaleLoss a b μ B M) := by
  obtain ⟨f,p,t⟩ := Contracts.solve n (forcing_contracts o h s z n r y e m V) (initial_price o h v)
  have u := adjusted_near o h s p R m
  exact ⟨adjusted μ T f,adjusted_classical o p,fun _ k => adjusted_bound o h s p k,
    adjusted_start o p,Near.regular z u y.inverse n,fixed_equation o p t⟩

end

end Corrector

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Corrector.adjusted_near
#print axioms MigrationGeometry.Carrier.Corrector.principal_difference
#print axioms MigrationGeometry.Carrier.Corrector.adjusted_distance
#print axioms MigrationGeometry.Carrier.Corrector.initial_price
#print axioms MigrationGeometry.Carrier.Corrector.fixed_equation
#print axioms MigrationGeometry.Carrier.Corrector.choose_margin
#print axioms MigrationGeometry.Carrier.Corrector.forcing_contracts
#print axioms MigrationGeometry.Carrier.Corrector.solve_correction
