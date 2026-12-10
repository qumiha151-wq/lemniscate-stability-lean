import Migration.FourierPhysicalFallbackSix
import Migration.FourierImmersionDilation

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.PhysicalFallbackSix

/-- The n-th angular derivative of the stored, unrounded tangent-angle series. -/
def angularJet (s : CertifiedSource) (n : ℕ) (t x : ℝ) : ℝ :=
  spatialField s.arrays.angle s.arrays.angleDen n t 1 x

theorem angular_jet_derivative (s : CertifiedSource) (n : ℕ) (t x : ℝ) :
    HasDerivAt (angularJet s n t) (angularJet s (n+1) t x) x :=
  spatialField_deriv _ _ _ _ _ _

theorem small_clock (h : Fin 6) : 0<(source h).arrays.clock ∧ (source h).arrays.clock≤1/5 := by
  have bounds : 0<(source h).arrays.rootDen ∧ 5*(source h).arrays.rootDen≤(source h).arrays.rootNum := by
    fin_cases h <;> decide +kernel
  have hp : (0:ℝ)<(source h).arrays.rootNum := by exact_mod_cast (show 0<(source h).arrays.rootNum by omega)
  have hd : (0:ℝ)<(source h).arrays.rootDen := by exact_mod_cast bounds.1
  have h5 : 5*((source h).arrays.rootDen:ℝ)≤(source h).arrays.rootNum := by exact_mod_cast bounds.2
  unfold SourceArrays.clock
  exact ⟨div_pos hd hp,(div_le_iff₀ hp).2 (by linarith only [h5])⟩

/-- A single angular position is used for both the measured and archived
derivatives. The three losses scale with the first, second and third powers
of the verified clock. -/
theorem angular_neighborhood (h : Fin 6) (t : ℝ) (v w j : ℝ→ℝ)
    (near : ∀x∈Set.Icc 0 (2*Real.pi),
      |v x-angularJet (source h) 1 t x|≤1/20000 ∧
      |w x-angularJet (source h) 2 t x|≤1/4000 ∧ |j x-angularJet (source h) 3 t x|≤1/800) :
    ∀y∈Set.Icc 0 (source h).arrays.period,
      let c:=(source h).arrays.clock
      |c*v (c*y)-(source h).arrays.spatial .v t y|≤1/100000 ∧
      |c^2*w (c*y)-(source h).arrays.spatial .w t y|≤1/100000 ∧
      |c^3*j (c*y)-(source h).arrays.spatial .j t y|≤1/100000 := by
  let s:=source h
  let c:=s.arrays.clock
  have ⟨pos,lt⟩:=small_clock h
  have sc:=SourceBatch164to226.arclength_scales s (membership h)
  intro y hy
  have arg : c*y∈Set.Icc 0 (2*Real.pi) := ⟨mul_nonneg pos.le hy.1,
    (mul_le_mul_of_nonneg_left hy.2 pos.le).trans (le_of_eq sc.2.2.2)⟩
  obtain ⟨e₁,e₂,e₃⟩:=near (c*y) arg
  have step (n : ℕ) (f : ℝ→ℝ) (a : ℝ) (loss : |f (c*y)-angularJet s n t (c*y)|≤a) :
      |c^n*f (c*y)-spatialField s.arrays.angle s.arrays.angleDen n t c y|≤(1/5:ℝ)^n*a := by
    have eq : spatialField s.arrays.angle s.arrays.angleDen n t c y=c^n*angularJet s n t (c*y) := by
      simp [spatialField,angularJet]
    rw [eq,←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg pos.le n)]
    exact mul_le_mul (pow_le_pow_left₀ pos.le lt n) loss (abs_nonneg _) (by positivity)
  have a:=step 1 v _ e₁
  have b:=step 2 w _ e₂
  have g:=step 3 j _ e₃
  norm_num only [pow_one,one_div,inv_pow] at a b g
  refine ⟨?_,?_,?_⟩
  · exact a.trans (by norm_num)
  · exact b.trans (by norm_num)
  · exact g.trans (by norm_num)

end MigrationGeometry.NormalJacobi.Rounding.Input.PhysicalFallbackSix
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.PhysicalFallbackSix.angular_neighborhood
