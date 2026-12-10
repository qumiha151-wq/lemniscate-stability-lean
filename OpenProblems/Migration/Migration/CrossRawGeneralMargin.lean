import Migration.RiccatiRawWidthTransfer

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.CertifiedSource
open FourierWitness Source226

private theorem character_norm {p : Poly} {t x r : ℝ} (h : eval t x p=(r:ℂ)) :
    |r|≤weight p := by
  have bound:=eval_bound p t x
  rwa [h,Complex.norm_real,Real.norm_eq_abs] at bound

/-- Three integer Fourier weights and the reality of the zero spatial
mode suffice for every pair of phases on any registered source. -/
theorem matrix_of_three_weights (s : CertifiedSource)
    (hz : ∀k, ∀a∈s.arrays.raw k, a.space=0 → a.im=0)
    (top : weight (topPolynomial F (s.poly .v) (s.poly .w) (s.poly .j) (s.poly .dc) (s.poly .b))=
      (s.row.norm0:ℝ))
    (low : (F:ℝ)^2*weight (lowPolynomial F (s.poly .v) (s.poly .da) (s.poly .b) (s.poly .a))=
      (s.row.norm1:ℝ))
    (cross : (40*(F:ℝ)^2)*weight (crossPolynomial F (s.poly .db) (s.poly .c) (s.poly .b) (s.poly .a))=
      (s.row.normX:ℝ)) (t x : ℝ) :
    let g:=fun k=>(s.arrays.value k t x).actual
    let lhs:=1/40-(s.row.charge:ℝ)/MixedCertificate.scale+|riccati01 (g .db) (g .c) (g .b) (g .a)|
    lhs≤riccati00 (g .v) (g .w) (g .j) (g .dc) (g .b) ∧ lhs≤riccati11 (g .v) (g .da) (g .b) (g .a) := by
  let v:=fun k=>(s.arrays.value k t x).center
  have e (k : FieldIndex) : eval t x (s.poly k)=(((F:ℝ)*v k:ℝ):ℂ) := by
    have ⟨hd,hg,_,_,_⟩:=of_decide_eq_true (show decide _=true from s.valid k)
    exact centerPoly_eval _ _ _ _ hd hg (hz k)
  have hf : 0<(F:ℝ) := by norm_num [F]
  have h₀ : (40*(F:ℝ)^4)*|riccati00 (v .v) (v .w) (v .j) (v .dc) (v .b)-1/40|≤
      weight (topPolynomial F (s.poly .v) (s.poly .w) (s.poly .j) (s.poly .dc) (s.poly .b)) := by
    rw [←abs_of_nonneg (show 0≤40*(F:ℝ)^4 by positivity),←abs_mul]
    apply character_norm (t:=t) (x:=x)
    simp only [topPolynomial,realScale,map_add,map_sub,map_mul,eval_C,e,riccati00]
    push_cast
    ring
  have h₁ : (40*(F:ℝ)^2)*|riccati11 (v .v) (v .da) (v .b) (v .a)-1/40|≤
      weight (lowPolynomial F (s.poly .v) (s.poly .da) (s.poly .b) (s.poly .a)) := by
    rw [←abs_of_nonneg (show 0≤40*(F:ℝ)^2 by positivity),←abs_mul]
    apply character_norm (t:=t) (x:=x)
    simp only [lowPolynomial,realScale,map_add,map_sub,map_mul,eval_C,e,riccati11]
    push_cast
    ring
  have hX : (F:ℝ)^2*|riccati01 (v .db) (v .c) (v .b) (v .a)|≤
      weight (crossPolynomial F (s.poly .db) (s.poly .c) (s.poly .b) (s.poly .a)) := by
    rw [←abs_of_nonneg (sq_nonneg (F:ℝ)),←abs_mul]
    apply character_norm (t:=t) (x:=x)
    simp only [crossPolynomial,realScale,map_add,map_sub,map_mul,eval_C,e,riccati01]
    push_cast
    ring
  apply s.margin t x <;> apply (le_div_iff₀ (by positivity)).2
  · rw [←top,mul_comm];exact h₀
  · rw [←low];linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (F:ℝ))]
  · rw [←cross];linarith only [mul_le_mul_of_nonneg_left hX (show 0≤40*(F:ℝ)^2 by positivity)]

end MigrationGeometry.NormalJacobi.Rounding.Input.CertifiedSource
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CertifiedSource.matrix_of_three_weights
