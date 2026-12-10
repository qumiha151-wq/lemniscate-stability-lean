import LengthGrowth.ActualFlow.RadialInitialLength
import LengthGrowth.ActualFlow.RadialSpectrumSum

noncomputable section
namespace LengthGrowth.RadialWiener

private theorem moment_swap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^2*y^4 + y^2*x^4 ≤ x*y^5+y*x^5 := by
  have pos : 0 ≤ x*y*(x-y)^2*(x^2+x*y+y^2) := by positivity
  nlinarith only [pos]

/-- Log-convex interpolation in precisely the combination needed by the
denominator estimate. All moments come from the same spectral amplitude. -/
theorem moment_interpolation {ι : Type*} (w A : ι → ℝ) (wp : ∀n,0≤w n) (ap : ∀n,0≤A n)
    (s : ∀j ∈ ({1,2,4,5} : Finset ℕ),Summable (fun n => w n^j*A n)) :
    (∑'n,w n^2*A n)*(∑'n,w n^4*A n) ≤ (∑'n,w n^1*A n)*(∑'n,w n^5*A n) := by
  let F := fun (i j : ℕ) (p : ι×ι) => (w p.1^i*A p.1)*(w p.2^j*A p.2)
  have prodS (i j) (hi : i ∈ ({1,2,4,5}:Finset ℕ)) (hj : j ∈ ({1,2,4,5}:Finset ℕ)) :
      Summable (F i j) := (s _ hi).mul_of_nonneg (s _ hj)
        (fun n => mul_nonneg (pow_nonneg (wp n) _) (ap n)) (fun n => mul_nonneg (pow_nonneg (wp n) _) (ap n))
  have eq (i j) (hi : i ∈ ({1,2,4,5}:Finset ℕ)) (hj : j ∈ ({1,2,4,5}:Finset ℕ)) :
      (∑'p,F i j p) = (∑'n,w n^i*A n)*(∑'n,w n^j*A n) := ((s _ hi).tsum_mul_tsum (s _ hj) (prodS i j hi hj)).symm
  have s24 := prodS 2 4 (by decide) (by decide)
  have s42 := prodS 4 2 (by decide) (by decide)
  have s15 := prodS 1 5 (by decide) (by decide)
  have s51 := prodS 5 1 (by decide) (by decide)
  have bound (p : ι×ι) : F 2 4 p + F 4 2 p ≤ F 1 5 p + F 5 1 p := by
    have h := mul_le_mul_of_nonneg_right (moment_swap (wp p.1) (wp p.2)) (mul_nonneg (ap p.1) (ap p.2))
    dsimp [F]
    nlinarith only [h]
  have h := (s24.add s42).tsum_le_tsum bound (s15.add s51)
  rw [s24.tsum_add s42,s15.tsum_add s51,eq 2 4 (by decide) (by decide),eq 4 2 (by decide) (by decide),
    eq 1 5 (by decide) (by decide),eq 5 1 (by decide) (by decide)] at h
  nlinarith only [h]

/-- Direct absorption in 2(1+D)N=Q with no infinite reciprocal expansion.
The quartic denominator is a polynomial in height and slope. -/
theorem absorb_finite_identity {e H M₂ M₄ N₀ N₁ Q₀ Q₁ D₀ D₁ : ℝ}
    (small : e ≤ basinRadius) (ep : 0≤e) (hp : 0≤H) (m2 : 0≤M₂) (n0 : 0≤N₀) (n1 : 0≤N₁)
    (d0 : D₀≤128*e) (d1 : D₁≤128*M₂)
    (q0 : Q₀≤3072*e*M₄) (q1 : Q₁≤3072*e*H)
    (interp : M₂*M₄≤e*H)
    (identity0 : N₀≤Q₀/2+D₀*N₀)
    (identity1 : N₁≤Q₁/2+D₀*N₁+D₁*N₀) : N₁≤H/512 := by
  unfold basinRadius at small
  have dh : D₀≤1/2 := by linarith
  have first : N₀≤3072*e*M₄ := by nlinarith [mul_le_mul_of_nonneg_right dh n0]
  have second : D₁*N₀≤128*3072*e^2*H := by
    calc
      D₁*N₀ ≤ (128*M₂)*N₀ := mul_le_mul_of_nonneg_right d1 n0
      _ ≤ (128*M₂)*(3072*e*M₄) := mul_le_mul_of_nonneg_left first (by positivity)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left interp (show 0≤128*3072*e by positivity)]
  have esq := mul_le_mul_of_nonneg_right small (mul_nonneg ep hp)
  have eH := mul_le_mul_of_nonneg_right small hp
  nlinarith [mul_le_mul_of_nonneg_right dh n1]

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.absorb_finite_identity
