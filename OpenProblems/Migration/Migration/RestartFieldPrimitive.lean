import Migration.RestartFieldDifferential

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.Field
variable {h : ℝ}

def primitive (a:Spectrum h) := multiplier primitiveSymbol primitiveSmall a

private def removeMeanSymbol (n:ℤ) : ℂ := if n=0 then 0 else 1
private theorem remove_small (n:ℤ) : ‖removeMeanSymbol n‖≤1 := by
  by_cases hn : n=0 <;> simp [removeMeanSymbol,hn]
private def removeMean (a:Spectrum h) := multiplier removeMeanSymbol remove_small a

private theorem field_removeMean (a:Spectrum h) (t:Icc (0:ℝ) h) (s:ℝ) :
    field (removeMean a) t s=field a t s-a 0 t := by
  let F:=fun n=>term a t s n-term (removeMean a) t s n
  have off (n:ℤ) (hn:n≠0) : F n=0 := by
    change a n t*wave n s-(removeMeanSymbol n*a n t)*wave n s=0
    simp [removeMeanSymbol,hn]
  have zero : F 0=a 0 t := by
    change a 0 t*wave 0 s-(removeMeanSymbol 0*a 0 t)*wave 0 s=a 0 t
    simp [wave,removeMeanSymbol]
  have val : (∑' n,F n)=a 0 t := (tsum_eq_single 0 off).trans zero
  have eqn := (term_summable a t s).of_norm.tsum_sub (term_summable (removeMean a) t s).of_norm
  change (∑' n,F n)=field a t s-field (removeMean a) t s at eqn
  rw [val] at eqn
  linear_combination eqn

theorem primitive_deriv (a:Spectrum h) (t:Icc (0:ℝ) h) (s:ℝ) :
    HasDerivAt (field (primitive a) t) (field a t s-a 0 t) s := by
  rw [←field_removeMean]
  apply field_hasDerivAt
  intro n
  change removeMeanSymbol n*a n t=(Complex.I*(n:ℂ))*(primitiveSymbol n*a n t)
  by_cases hn : n=0
  · simp [hn,removeMeanSymbol]
  · have hC : (n:ℂ)≠0 := by exact_mod_cast hn
    have one : Complex.I*(n:ℂ)*primitiveSymbol n=1 := by
      unfold primitiveSymbol
      push_cast
      field_simp [hC]
      linear_combination -Complex.I_sq
    rw [←mul_assoc,one,removeMeanSymbol,if_neg hn]

theorem primitive_zero (a:Spectrum h) (t:Icc (0:ℝ) h) : primitive a 0 t=0 := by
  change primitiveSymbol 0*a 0 t=0
  simp [primitiveSymbol]

def stressSpectrum (x:Spectrum h) : Spectrum h :=
  let v:=tangentRate x
  let w:=secondRate x
  let sq:=product v v
  product w w+(-1/2:ℝ) • product sq sq

theorem stress_field (x:Spectrum h) (t:Icc (0:ℝ) h) (s:ℝ) :
    field (stressSpectrum x) t s=
    (field (secondRate x) t s)^2-(field (tangentRate x) t s)^4/2 := by
  simp only [stressSpectrum,field_add,field_product,field_real_smul]
  push_cast
  ring

theorem polynomial_field (x:Spectrum h) (t:Icc (0:ℝ) h) (s:ℝ) :
    field (angleRhs x) t s=
      -(5/2:ℂ)*(field (tangentRate x) t s)^2*field (secondRate x) t s+
      field (tangentRate x) t s*field (primitive (stressSpectrum x)) t s := by
  unfold angleRhs
  change field ((-(5/2):ℝ) • product (product (tangentRate x) (tangentRate x)) (secondRate x)
    +product (tangentRate x) (primitive (stressSpectrum x))) t s=_
  simp only [field_add,field_product,field_real_smul]
  push_cast
  ring

end MigrationGeometry.RestartDuhamel.Field
#print axioms MigrationGeometry.RestartDuhamel.Field.primitive_deriv
#print axioms MigrationGeometry.RestartDuhamel.Field.polynomial_field
