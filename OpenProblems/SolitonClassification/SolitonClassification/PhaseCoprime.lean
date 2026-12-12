import SolitonClassification.CubicCrossing

noncomputable section
open Filter Topology
namespace ClosedSimilarity.SlowStress

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An exact obstruction to a common divisor of the phase and turn counts.
X is sampled once per fast cycle. A divisor d would give a map F advancing
m/d samples. The derivative hypothesis compares that map to a reference
return with a differentiable local period. -/
theorem phase_coprime {m n : ℕ} (hm : 0 < m) (X : ℕ → E)
    (hx : Function.Periodic X m)
    (primitive : ∀ j, 0 < j → X j = X 0 → m ≤ j)
    (maps : ∀ d : ℕ, 1 < d → d ∣ m → d ∣ n →
      ∃ (Φ : E × ℝ → E) (p : E → ℝ) (z : E) (F : E → E) (S : Set E) (η : ℝ),
      DifferentiableAt ℝ p z ∧ DifferentiableAt ℝ Φ (z,p z) ∧
      (∀ᶠ x in 𝓝 z, Φ (x,p x) = x) ∧ (∀ᶠ x in 𝓝 z, p (Φ (x,p z)) = p x) ∧
      Convex ℝ S ∧ (∀ i, X (i*(m/d)) ∈ S) ∧ (∀ x ∈ S, DifferentiableAt ℝ F x) ∧
      0 ≤ η ∧ (d:ℝ)*(1+d*‖fderiv ℝ (fun x => Φ (x,p z)) z -
        ContinuousLinearMap.id ℝ E‖)*η < 1 ∧
      (∀ x ∈ S, ‖fderiv ℝ F x - fderiv ℝ (fun y => Φ (y,p z)) z‖ ≤ η) ∧
      ∀ i, X ((i+1)*(m/d)) = F (X (i*(m/d)))) :
    Nat.Coprime m n := by
  let d := Nat.gcd m n
  have dp : 0 < d := Nat.gcd_pos_of_pos_left n hm
  have dm : d ∣ m := Nat.gcd_dvd_left m n
  have dn : d ∣ n := Nat.gcd_dvd_right m n
  change d = 1
  by_contra ne
  have big : 1 < d := by omega
  obtain ⟨Φ,p,z,F,S,η,hp,hΦ,ret,inv,cv,inside,df,ep,gap,near,orb⟩ := maps d big dm dn
  let u (i : ℕ) := X (i*(m/d))
  have hu : Function.Periodic u d := by
    intro i
    simp only [u,Nat.add_mul,Nat.mul_div_cancel' dm,hx (i*(m/d))]
  have h := period_cycle dp Φ p z hp hΦ ret inv u hu cv inside F df ep gap near orb 0
  have same : X (m/d) = X 0 := by simpa [u] using h
  have pos : 0 < m/d := Nat.div_pos (Nat.le_of_dvd hm dm) dp
  exact (Nat.div_lt_self hm big).not_ge (primitive (m/d) pos same)

end ClosedSimilarity.SlowStress
#print axioms ClosedSimilarity.SlowStress.phase_coprime
