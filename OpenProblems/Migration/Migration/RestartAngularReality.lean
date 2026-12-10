import Migration.RestartDuhamelExistence

noncomputable section
open Set MeasureTheory
open scoped ComplexConjugate
namespace MigrationGeometry.RestartDuhamel
namespace AngularReality
variable {h : ℝ}
set_option maxHeartbeats 1000000

private def rev : ℤ ≃ ℤ where
  toFun n := -n
  invFun n := -n
  left_inv := neg_neg
  right_inv := neg_neg

private theorem path_star_norm (f : Path h) : ‖star f‖=‖f‖ := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    change ‖conj (f t)‖≤‖f‖
    rw [Complex.norm_conj]
    exact f.norm_coe_le_norm t
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    have b: ‖conj (f t)‖≤‖star f‖ := (star f).norm_coe_le_norm t
    simpa only [Complex.norm_conj] using b

/-- Complex conjugation of the Fourier series in the spatial variable. -/
def reflect (x : Spectrum h) : Spectrum h := by
  let f : ℤ → Path h := fun n => star (x (-n))
  have nf (n:ℤ) : ‖f n‖=‖x (-n)‖ := path_star_norm (x (-n))
  have hs : Summable ((fun n:ℤ=>‖x n‖) ∘ rev) := rev.summable_iff.mpr (abs_summable x)
  refine ⟨f, memℓp_gen ?_⟩
  simp only [ENNReal.toReal_one,Real.rpow_one,nf]
  exact hs

theorem reflect_apply (x : Spectrum h) (n : ℤ) (t : Icc (0:ℝ) h) :
    reflect x n t=conj (x (-n) t) := rfl

theorem reflect_reflect (x : Spectrum h) : reflect (reflect x)=x := by
  apply Subtype.ext;funext n
  change star (star (x (- -n)))=x n
  simp

theorem reflect_norm (x : Spectrum h) : ‖reflect x‖=‖x‖ := by
  rw [←abs_total (reflect x),←abs_total x]
  change (∑' n : ℤ, ‖star (x (-n))‖)=∑' n : ℤ,‖x n‖
  simp only [path_star_norm]
  exact rev.tsum_eq (fun n => ‖x n‖)

theorem reflect_add (x y : Spectrum h) : reflect (x+y)=reflect x+reflect y := by
  apply Subtype.ext;funext n
  exact star_add (x (-n)) (y (-n))

theorem reflect_sub (x y : Spectrum h) : reflect (x-y)=reflect x-reflect y := by
  apply Subtype.ext;funext n
  exact star_sub (x (-n)) (y (-n))

theorem reflect_isometry : Isometry (reflect (h:=h)) := by
  apply Isometry.of_dist_eq
  intro x y
  simp only [dist_eq_norm,←reflect_sub,reflect_norm]

theorem reflect_real_smul (r : ℝ) (x : Spectrum h) : reflect (r • x)=r • reflect x := by
  apply Subtype.ext;funext n
  apply ContinuousMap.ext;intro t
  change conj ((r:ℂ)*x (-n) t)=(r:ℂ)*conj (x (-n) t)
  simp

theorem reflect_product (x y : Spectrum h) : reflect (product x y)=product (reflect x) (reflect y) := by
  apply Subtype.ext;funext n
  change star (∑' k : ℤ,x k*y (-n-k))=∑' k : ℤ,star (x (-k))*star (y (-(n-k)))
  rw [tsum_star,←rev.tsum_eq (fun k : ℤ=>star (x k*y (-n-k)))]
  apply tsum_congr;intro k
  change star (x (-k)*y (-n- -k))=_
  rw [show -n- -k= -(n-k) by omega,star_mul,mul_comm]

theorem reflect_multiplier (p : ℤ→ℂ) (hb : ∀n,‖p n‖≤1)
    (hp : ∀n,conj (p (-n))=p n) (x : Spectrum h) :
    reflect (multiplier p hb x)=multiplier p hb (reflect x) := by
  apply Subtype.ext;funext n
  apply ContinuousMap.ext; intro t
  change conj (p (-n)*x (-n) t)=p n*conj (x (-n) t)
  rw [map_mul,hp]

theorem reflect_rhs (x : Spectrum h) : reflect (angleRhs x)=angleRhs (reflect x) := by
  have p₁ (n:ℤ) : conj (firstSymbol (-n))=firstSymbol n := by
    simp [firstSymbol]
    ring
  have p₂ (n:ℤ) : conj (secondSymbol (-n))=secondSymbol n := by
    simp [secondSymbol]
  have pD (n:ℤ) : conj (primitiveSymbol (-n))=primitiveSymbol n := by
    simp [primitiveSymbol]
  simp only [angleRhs,reflect_add,reflect_real_smul,reflect_product,
    reflect_multiplier firstSymbol firstSmall p₁,reflect_multiplier secondSymbol secondSmall p₂,
    reflect_multiplier primitiveSymbol primitiveSmall pD]

end AngularReality
end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngularReality.reflect_rhs
