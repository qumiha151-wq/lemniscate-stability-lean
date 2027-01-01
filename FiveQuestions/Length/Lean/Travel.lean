module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Local elastic energy flux, reconstruction of the tangent and
two radius iterations. The spatial estimates supplying the recurrence
are proved in the accompanying paper. -/
public noncomputable section
open Filter
namespace FiveQuestions.Travel

theorem tangent {a b e p x y : ℝ}
    (hx : x = e*a-p*b) (hy : y = e*b+p*a) :
    (e^2+p^2)*a = e*x+p*y ∧ (e^2+p^2)*b = e*y-p*x := by
  rw [hx,hy]
  constructor <;> ring

theorem virial {k v : ℝ → ℝ} {s F : ℝ}
    (hk : HasDerivAt k (v s) s)
    (hv : HasDerivAt v (F-(k s)^3/2) s) :
    HasDerivAt (fun x => k x*v x)
      (((k s)^2/2)^2+(v s)^2-3*((k s)^2/2)^2+k s*F) s := by
  convert hk.mul hv using 1 <;> first | rfl | ring

/-- The last term on the left is the variation of the line element. -/
theorem local_loss {k p F g : ℝ → ℝ} {s h : ℝ}
    (hk : HasDerivAt k (p s) s) (hp : HasDerivAt p (F s-k s^3/2) s)
    (hF : HasDerivAt F (g s) s) (hg : HasDerivAt g h s) :
    HasDerivAt (fun x => p x*F x-k x*g x)
      (k s*(-h-k s^2*F s)+k s^2/2*(k s*F s)+F s^2) s := by
  convert (hp.mul hF).sub (hk.mul hg) using 1 <;> first | rfl | ring

theorem flux (k p f n t h : ℝ) :
    -(k^2/2)*f*n - (h+k*n)*k*f - 2*t*p*f =
    -f*((3*(k^2/2)*n+2*p*t)+k*h) := by ring

/-- The two alternatives when the entire closed curve has been excluded. -/
theorem short_path {l e H d w E δ : ℝ} (he : 0 ≤ e) (heH : e ≤ H)
    (hδ : 0 < δ) (hl : 0 ≤ l) (hE : e*l ≤ E) (hd : 0 ≤ d)
    (h : l*d = δ^2*H^2 ∨ l^3*d = δ^6*w^2*H^2) :
    δ^2*e^3 ≤ E*d ∨ δ^6*w^2*e^5 ≤ E^3*d := by
  have he2 := pow_le_pow_left₀ he heH 2
  rcases h with h|h
  · left
    calc
      _ ≤ e*(δ^2*H^2) := by
        rw [show δ^2*e^3=e*(δ^2*e^2) by ring]
        gcongr
      _ = e*l*d := by rw [← h]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hE hd
  · right
    calc
      _ ≤ e^3*(δ^6*w^2*H^2) := by
        rw [show δ^6*w^2*e^5=e^3*(δ^6*w^2*e^2) by ring]
        gcongr
      _ = (e*l)^3*d := by rw [← h]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hE 3) hd

/-- The initial energy is allowed to be arbitrarily large but finite. -/
theorem dyadic {A B : ℕ → ℝ} {C M : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, A n ≤ A (n+1)/128+C*B n)
    (hb : ∀ n, B (n+1) ≤ 64*B n)
    (hn : ∀ n, 0 ≤ B n) (hm : ∀ n, A n ≤ M) :
    A 0 ≤ 2*C*B 0 := by
  have step : ∀ n i : ℕ, A i ≤ (1/128:ℝ)^n*M+2*C*B i := by
    intro n
    induction n with
    | zero =>
      intro i
      rw [pow_zero,one_mul]
      exact (hm i).trans (le_add_of_nonneg_right (by have := hn i; positivity))
    | succ n ih =>
      intro i
      rw [pow_succ]
      linarith only [h i,ih (i+1),mul_le_mul_of_nonneg_left (hb i) hC]
  have ht : Tendsto (fun n : ℕ => (1/128:ℝ)^n*M+2*C*B 0)
      atTop (nhds (2*C*B 0)) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/128) (by norm_num : (1:ℝ)/128 < 1)).mul_const M).add_const (2*C*B 0))
  exact ge_of_tendsto' ht (fun i => step i 0)

/-- At each step reduce the cube bound by a factor eight. -/
theorem layers {A : ℝ → ℝ} {K : ℝ} (hk : 0 < K)
    (step : ∀ r b, 1 ≤ b → A r ≤ b^3 → A (r+K*b) ≤ (b/2)^3)
    (r b : ℝ) (hb : 0 < b) (ha : A r ≤ b^3) :
    ∃ x, r ≤ x ∧ x ≤ r+2*K*b ∧ A x ≤ 1 := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt b (by norm_num : (1:ℝ) < 2)
  induction n generalizing r b with
  | zero =>
    rw [pow_zero] at hn
    exact ⟨r, le_rfl, le_add_of_nonneg_right (by positivity),
      ha.trans (by simpa using pow_le_pow_left₀ hb.le hn.le 3)⟩
  | succ n ih =>
    by_cases h : b < 1
    · exact ⟨r, le_rfl, le_add_of_nonneg_right (by positivity),
        ha.trans (by simpa using pow_le_pow_left₀ hb.le h.le 3)⟩
    · rw [pow_succ] at hn
      obtain ⟨x,hx,hy,hz⟩ := ih (r+K*b) (b/2) (by positivity)
        (step r b (le_of_not_gt h) ha) (by linarith)
      exact ⟨x, (le_add_of_nonneg_right (by positivity)).trans hx, by linarith, hz⟩

theorem last_arc {q e L K : ℝ} (hq : 0 < q) (hk : 1 ≤ K)
    (he : 0 ≤ e) (hu : e*q ≤ 1) (hv : L ≤ q/2)
    (h : K*q ≤ L ∨ 1 ≤ L*e) : False := by
  rcases h with h|h
  · nlinarith
  · nlinarith only [h,hu,mul_le_mul_of_nonneg_right hv he]

#print axioms tangent
#print axioms virial
#print axioms local_loss
#print axioms flux
#print axioms short_path
#print axioms dyadic
#print axioms layers
#print axioms last_arc
end FiveQuestions.Travel
