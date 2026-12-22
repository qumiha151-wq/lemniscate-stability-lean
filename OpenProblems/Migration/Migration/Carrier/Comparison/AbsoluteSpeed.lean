import Migration.Carrier.Comparison.VectorDefect

/-! # Positive square roots and the true parameter speed -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Comparison

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}

open Assembly

variable {u v₀ : Code t₀ t₁} {f r : Wiener.Field t₀ t₁}

variable {F : Wiener.Field t₀ t₁ → Wiener.Field t₀ t₁}

theorem root_ball (n : 0 < N) (h : Cap N j (f-1) M) (k : M ≤ 1/2) :
    ∃ v, Cap N j v M ∧ (1+v)^2 = f := by
  let c := ((1/2:ℝ):ℂ)
  let F (u : Wiener.Field t₀ t₁) := c • ((f-1)-u^2)
  have d : ‖c‖ = 1/2 := Complex.norm_of_nonneg (by norm_num)
  have m : Contracts N j F M := by
    intro u v L p q e
    have w := (((p.add q).mul e).neg.smul c)
    rw [show F u - F v = c • (-((u+v)*(u-v))) by
      unfold F; rw [← smul_sub]; congr 1; ring]
    exact w.enlarge (by rw [d]; nlinarith [e.nn])
  have o : Cap N j (F 0) (M/2) := by
    simpa [F,d,div_eq_mul_inv,mul_comm] using h.smul c
  obtain ⟨v,b,i⟩ := m.solve n o
  refine ⟨v,b,?_⟩
  funext y
  have s : c*((f y-1)-(v y)^2) = v y := congrFun i y
  rw [show c = (2:ℂ)⁻¹ by simp [c]] at s
  simp only [Pi.pow_apply,Pi.add_apply,Pi.one_apply]
  linear_combination -2*s

def modulus (f : Wiener.Field t₀ t₁) : Wiener.Field t₀ t₁ := fun y => ‖f y‖

theorem cap_modulus (n : 0 < N) (h : Cap N j (f*star f-1) M) (k : M ≤ 1/2) :
    Cap N j (modulus f-1) M := by
  obtain ⟨v,b,d⟩ := root_ball n h k
  have m : 1+v = modulus f := by
    funext y
    have t : (1+v y)^2 = (‖f y‖:ℂ)^2 :=
      (congrFun d y).trans (Complex.mul_conj' (f y))
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp t).resolve_right ?_
    intro j
    have r := congrArg Complex.re j
    simp only [Complex.add_re,Complex.one_re,Complex.neg_re,Complex.ofReal_re] at r
    linarith [(abs_le.mp ((Complex.abs_re_le_norm (v y)).trans ((b.point y).trans k))).1,
      norm_nonneg (f y)]
  rwa [← m,add_sub_cancel_left]

end

/-! ## Relative change of speed in weighted Fourier norm -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}


variable {A B D E : Sequence} {f : Site → ℂ}

def magnitude (A : Sequence) : Sequence := fun N t x => ‖A N t x‖

theorem Uniform.tracks (u : Uniform A) (S : ℝ) (j : ℕ) : Tracks S j A A := by
  obtain ⟨M,l,h⟩ := u S j
  refine ⟨M,l,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℤ)] with N n a b k
  rw [sub_self]
  exact ⟨h k n,h k n,(Wiener.Bound.zero _ _ _).enlarge (by positivity)⟩

theorem Tracks.relative_modulus (d : Tracks S j A B)
    (r : Uniform B⁻¹)
    (v : ∀ {N : ℤ}, 0 < N → ∀ t ∈ Icc 0 S, ∀ x, B N t x ≠ 0) :
    Small S j (magnitude (A/B)-1) := by
  have e := d.divide (D:=B) (E:=B) (r.tracks S j)
  have k := (e.mul e.star).sub (Tracks.constant S j 1)
  have m : Small S j (A/B*Star.star (A/B)-1) := by
    apply k.error_zero
    intro N n t p x
    change (B N t x/B N t x)*conj (B N t x/B N t x)-1 = 0
    rw [div_self (v n t p x),map_one,mul_one,sub_self]
  obtain ⟨C,l,h⟩ := m
  refine ⟨C,l,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℤ),Orbit.eventually_small C zero_lt_one]
    with N u n z a b s
  exact cap_modulus (f:=fieldOf (A/B) N) n (u s) (by linarith)

end

/-! ## Recover absolute speed without differentiating a square root -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}


variable {A B D E : Sequence} {f : Site → ℂ}

theorem Small.congr (u : Small S j A)
    (e : ∀ᶠ N : ℤ in atTop, ∀ t ∈ Icc 0 S, ∀ x, A N t x = B N t x) : Small S j B := by
  obtain ⟨C,l,h⟩ := u
  refine ⟨C,l,?_⟩
  filter_upwards [h,e] with N k f a b s
  rw [show fieldOf (t₀:=a) (t₁:=b) B N = fieldOf A N from
    funext fun p => (f p.1 (s p.1.property) p.2).symm]
  exact k s

theorem Small.product (u : Small S j A) (d : Tracks S j B D) : Small S j (A*B) := by
  obtain ⟨C,l,h⟩ := u
  obtain ⟨K,k,w⟩ := d
  refine ⟨C*K,by positivity,?_⟩
  filter_upwards [h,w] with N y c a b p
  have s := (y p).mul (c p).1
  rw [mul_right_comm] at s
  exact s

theorem Tracks.magnitude_bound (d : Tracks S j A B) (r : Uniform B⁻¹)
    (m : Uniform (magnitude B))
    (v : ∀ {N : ℤ}, 0 < N → ∀ t ∈ Icc 0 S, ∀ x, B N t x ≠ 0) :
    Tracks S j (magnitude A) (magnitude B) := by
  have z := m.tracks S j
  apply z.change
  apply ((d.relative_modulus r v).product z).congr
  filter_upwards [eventually_gt_atTop (0:ℤ)] with N n t p x
  change ((‖A N t x/B N t x‖:ℂ)-1)*(‖B N t x‖:ℂ) = (‖A N t x‖:ℂ)-(‖B N t x‖:ℂ)
  rw [norm_div,Complex.ofReal_div,sub_mul,div_mul_cancel₀ _ (by simpa using v n t p x),one_mul]

end

end Comparison

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Comparison.root_ball
#print axioms MigrationGeometry.Carrier.Comparison.cap_modulus
#print axioms MigrationGeometry.Carrier.Comparison.Tracks.relative_modulus
#print axioms MigrationGeometry.Carrier.Comparison.Small.product
#print axioms MigrationGeometry.Carrier.Comparison.Tracks.magnitude_bound
