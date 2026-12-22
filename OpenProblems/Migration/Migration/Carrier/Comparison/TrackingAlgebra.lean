import Migration.Carrier.Comparison.WienerInverse

/-! # Weighted comparison estimates under arithmetic and inversion -/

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


variable {A B D E : Sequence} {f : Site → ℂ}

def Tracks (S : ℝ) (j : ℕ) (A B : Sequence) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ᶠ N : ℤ in atTop, ∀ {a b : ℝ}, Icc a b ⊆ Icc 0 S →
    Cap N j (fieldOf (t₀:=a) (t₁:=b) A N) C ∧ Cap N j (fieldOf (t₀:=a) (t₁:=b) B N) C ∧
      Cap N j (fieldOf (t₀:=a) (t₁:=b) A N - fieldOf B N) (C*(N:ℝ)⁻¹)

theorem Approximates.tracks (u : Approximates A f) (S : ℝ) (j : ℕ) :
    Tracks S j A (along f) := by
  obtain ⟨K,l,h⟩ := u.regular.uniform S j
  obtain ⟨M,p,g⟩ := u.error S j
  refine ⟨M+K,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℤ)] with N n a b k
  have d := g k n
  have z := h k n
  have v := d.add z
  rw [sub_add_cancel] at v
  exact ⟨v.enlarge (add_le_add_left (mul_le_of_le_one_right p (Orbit.unit_e n)) _),
    z.enlarge (le_add_of_nonneg_left p),
    d.enlarge (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right l) (by positivity))⟩

theorem Tracks.constant (S : ℝ) (j : ℕ) (c : ℂ) :
    Tracks S j (fun _ _ _ => c) (fun _ _ _ => c) := by
  refine ⟨‖c‖,norm_nonneg _,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℤ)] with N n a b _
  rw [sub_self]
  exact ⟨Wiener.Bound.cap_const N j c,Wiener.Bound.cap_const N j c,
    (Wiener.Bound.zero _ _ _).enlarge (by positivity)⟩

variable (r : Tracks S j A B)
include r

theorem Tracks.sub (u : Tracks S j D E) : Tracks S j (A-D) (B-E) := by
  obtain ⟨M,l,h⟩ := r
  obtain ⟨K,p,v⟩ := u
  refine ⟨M+K,add_nonneg l p,?_⟩
  filter_upwards [h,v] with N d e a b k
  obtain ⟨c,m,w⟩ := d k
  obtain ⟨g,y,t⟩ := e k
  have f := w.sub t
  rw [sub_sub_sub_comm,← add_mul] at f
  exact ⟨c.sub g,m.sub y,f⟩

theorem Tracks.star : Tracks S j (star A) (star B) := by
  obtain ⟨M,l,h⟩ := r
  refine ⟨M,l,?_⟩
  filter_upwards [h] with N d a b k
  obtain ⟨c,m,w⟩ := d k
  have t := w.cap_star
  rw [star_sub] at t
  exact ⟨c.cap_star,m.cap_star,t⟩

end

/-! ## Products, powers and conjugation preserve the small error -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}


variable {A B D E : Sequence} {f : Site → ℂ}

variable (r : Tracks S j A B)
include r

theorem Tracks.add (u : Tracks S j D E) : Tracks S j (A+D) (B+E) := by
  obtain ⟨M,l,h⟩ := r
  obtain ⟨K,p,v⟩ := u
  refine ⟨M+K,add_nonneg l p,?_⟩
  filter_upwards [h,v] with N d e t₀ t₁ k
  obtain ⟨c,m,w⟩ := d k
  obtain ⟨g,y,t⟩ := e k
  have f := w.add t
  rw [← add_mul,show ∀ a b c d : Wiener.Field t₀ t₁, (a-b)+(c-d) = a+c-(b+d) from
    fun _ _ _ _ => by abel] at f
  exact ⟨c.add g,m.add y,f⟩

theorem Tracks.mul (u : Tracks S j D E) : Tracks S j (A*D) (B*E) := by
  obtain ⟨M,l,h⟩ := r
  obtain ⟨K,p,v⟩ := u
  refine ⟨M*K+M*K,by positivity,?_⟩
  filter_upwards [h,v] with N d e t₀ t₁ k
  obtain ⟨c,m,w⟩ := d k
  obtain ⟨g,y,t⟩ := e k
  have f := (w.mul g).add (m.mul t)
  rw [show ∀ a b c d : Wiener.Field t₀ t₁, (a-b)*c+b*(c-d) = a*c-b*d from
    fun _ _ _ _ => by ring, show M*(N:ℝ)⁻¹*K+M*(K*(N:ℝ)⁻¹) =
      (M*K+M*K)*(N:ℝ)⁻¹ by ring] at f
  have w := le_add_of_nonneg_right (mul_nonneg l p) (a:=M*K)
  exact ⟨(c.mul g).enlarge w,(m.mul y).enlarge w,f⟩

theorem Tracks.pow (n : ℕ) : Tracks S j (A^n) (B^n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact Tracks.constant S j 1
  | succ n d =>
    simp only [pow_succ]; exact d.mul r

end

/-! ## Reciprocal tracking and the exact unit identity -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}


variable {A B D E : Sequence} {f : Site → ℂ}

theorem Tracks.inverse (r : Tracks S j A B) (v : Uniform B⁻¹)
    (l : ∀ {N : ℤ}, 0 < N → ∀ t ∈ Icc 0 S, ∀ x, B N t x ≠ 0) :
    Tracks S j A⁻¹ B⁻¹ := by
  obtain ⟨M,p,d⟩ := r
  obtain ⟨K,k,c⟩ := v S j
  refine ⟨2*K+2*K*K*M,by positivity,?_⟩
  filter_upwards [d,eventually_gt_atTop (0:ℤ),Orbit.eventually_small (K*M) zero_lt_one]
    with N h n e a b z
  obtain ⟨_,_,u⟩ := h z
  have i : fieldOf (t₀:=a) (t₁:=b) B N * (fieldOf B N)⁻¹ = 1 := by
    funext y
    exact mul_inv_cancel₀ (l n y.1 (z y.1.property) y.2)
  have t : K*(M*(N:ℝ)⁻¹) ≤ 1/2 := by rw [← mul_assoc]; linarith
  have w : Cap N j (fieldOf (t₀:=a) (t₁:=b) B N)⁻¹ K := c z n
  obtain ⟨s,y⟩ := cap_perturb n w ((mul_comm _ _).trans i) u t
  have gt : 2*K ≤ 2*K+2*K*K*M := le_add_of_nonneg_right (by positivity)
  refine ⟨s.enlarge gt,w.enlarge ((by linarith : K ≤ 2*K).trans gt),
    (cap_difference s w y i u).enlarge ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem Tracks.error_zero (r : Tracks S j A B)
    (l : ∀ {N : ℤ}, 0 < N → ∀ t ∈ Icc 0 S, ∀ x, B N t x = 0) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ N : ℤ in atTop, ∀ {a b : ℝ}, Icc a b ⊆ Icc 0 S →
      Cap N j (fieldOf (t₀:=a) (t₁:=b) A N) (C*(N:ℝ)⁻¹) := by
  obtain ⟨C,c,d⟩ := r
  refine ⟨C,c,?_⟩
  filter_upwards [d,eventually_gt_atTop (0:ℤ)] with N h n a b z
  have e : fieldOf (t₀:=a) (t₁:=b) B N = 0 :=
    funext (fun y => l n y.1 (z y.1.property) y.2)
  simpa only [e,sub_zero] using (h z).2.2

end

end Comparison

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Comparison.Approximates.tracks
#print axioms MigrationGeometry.Carrier.Comparison.Tracks.sub
#print axioms MigrationGeometry.Carrier.Comparison.Tracks.star
#print axioms MigrationGeometry.Carrier.Comparison.Tracks.mul
#print axioms MigrationGeometry.Carrier.Comparison.Tracks.pow
#print axioms MigrationGeometry.Carrier.Comparison.Tracks.inverse
#print axioms MigrationGeometry.Carrier.Comparison.Tracks.error_zero
