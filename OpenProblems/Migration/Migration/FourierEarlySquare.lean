import Migration.RiccatiFourierForm
import Migration.RiccatiEarlyFallback

noncomputable section
namespace MigrationGeometry.NormalJacobi.FourierWitness

def earlyPotential (v w : ℝ) : ℝ := (29/16)*v^4+w^2/2

def earlySquareDefect (V W H : Poly) (B : ℝ) : Poly :=
  C (29/16)*V^4+C (1/2)*W^2+H^2-C (B:ℂ)

/-- A scalar square accounts for sign cancellations across Fourier modes. -/
theorem early_potential_le (V W H : Poly) (B t x v w h : ℝ)
    (hv : eval t x V=(v:ℂ)) (hw : eval t x W=(w:ℂ)) (hh : eval t x H=(h:ℂ)) :
    earlyPotential v w ≤ B+weight (earlySquareDefect V W H B) := by
  have value : eval t x (earlySquareDefect V W H B)=((earlyPotential v w+h^2-B:ℝ):ℂ) := by
    simp [earlySquareDefect,hv,hw,hh,earlyPotential]
    ring
  have mass:=eval_bound (earlySquareDefect V W H B) t x
  rw [value,Complex.norm_real,Real.norm_eq_abs] at mass
  linarith only [mass,le_abs_self (earlyPotential v w+h^2-B),sq_nonneg h]

/-- A one-hundredth reserve absorbs a simultaneous error of one ten-thousandth
in curvature and its first derivative on the first 92 physical half-intervals. -/
theorem early_potential_perturbed {v w k g E : ℝ} (ref : earlyPotential v w+1/100≤E)
    (ecap : E≤11) (ek : |k-v|≤1/10000) (eg : |g-w|≤1/10000) : earlyPotential k g≤E := by
  have v4 : v^4≤16 := by unfold earlyPotential at ref;nlinarith only [ref,ecap,sq_nonneg w]
  have w2 : w^2≤25 := by unfold earlyPotential at ref;nlinarith only [ref,ecap,show 0≤v^4 by positivity]
  have av : |v|≤2 := by
    by_contra! large
    have p:=pow_lt_pow_left₀ large (by positivity) (by decide : (4:ℕ)≠0)
    have eq : |v|^4=v^4 := by rw [show |v|^4=(|v|^2)^2 by ring,sq_abs];ring
    rw [eq] at p
    norm_num at p
    exact (not_lt_of_ge v4) p
  have aw : |w|≤5 := by rw [←Real.sqrt_sq_eq_abs];exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num at w2 ⊢;exact w2⟩
  have tri (a b : ℝ) : |a|≤|a-b|+|b| := by simpa only [sub_add_cancel] using abs_add_le (a-b) b
  have ak : |k|≤201/100 := by linarith only [tri k v,ek,av]
  have ag : |g|≤501/100 := by linarith only [tri g w,eg,aw]
  have sumk : |k+v|≤401/100 := by linarith only [abs_add_le k v,ak,av]
  have sumg : |g+w|≤1001/100 := by linarith only [abs_add_le g w,ag,aw]
  have sk:=pow_le_pow_left₀ (abs_nonneg k) ak 2
  have sv:=pow_le_pow_left₀ (abs_nonneg v) av 2
  simp only [sq_abs] at sk sv
  have qk : |k^2+v^2|≤81/10 := by rw [abs_of_nonneg (by positivity)];linarith only [sk,sv]
  have dif : |k^4-v^4|≤(1/10000)*(401/100)*(81/10) := by
    rw [show k^4-v^4=(k-v)*(k+v)*(k^2+v^2) by ring,abs_mul,abs_mul]
    gcongr
  have difg : |g^2-w^2|≤(1/10000)*(1001/100) := by
    rw [show g^2-w^2=(g-w)*(g+w) by ring,abs_mul]
    gcongr
  unfold earlyPotential at ref ⊢
  linarith only [ref,dif,difg,le_abs_self (k^4-v^4),le_abs_self (g^2-w^2)]

end MigrationGeometry.NormalJacobi.FourierWitness
#print axioms MigrationGeometry.NormalJacobi.FourierWitness.early_potential_perturbed
