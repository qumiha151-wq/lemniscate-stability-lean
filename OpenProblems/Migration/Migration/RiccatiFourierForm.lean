import Migration.RiccatiSpectralBound
import Mathlib.Algebra.MonoidAlgebra.Basic

noncomputable section
namespace MigrationGeometry.NormalJacobi.FourierWitness

abbrev Poly := AddMonoidAlgebra ℂ (ℤ × ℤ)

/-- A character on the two-torus, with integer time and space frequencies. -/
def phase (t x : ℝ) : Multiplicative (ℤ × ℤ) →* ℂ where
  toFun p := Complex.exp ((((p.toAdd.1:ℝ)*t+(p.toAdd.2:ℝ)*x:ℝ):ℂ)*Complex.I)
  map_one' := by simp
  map_mul' p q := by
    change Complex.exp (((((p.toAdd.1+q.toAdd.1:ℤ):ℝ)*t+((p.toAdd.2+q.toAdd.2:ℤ):ℝ)*x:ℝ):ℂ)*Complex.I)=_
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring

theorem phase_norm (t x : ℝ) (k : ℤ×ℤ) : ‖phase t x (.ofAdd k)‖=1 := by
  simp [phase, Complex.norm_exp]

def eval (t x : ℝ) : Poly →ₐ[ℂ] ℂ := AddMonoidAlgebra.lift ℂ ℂ (ℤ × ℤ) (phase t x)

def weight (f : Poly) : ℝ :=
  f.coeff.sum (fun _ c => |c.re|+|c.im|)

theorem eval_bound (f : Poly) (t x : ℝ) : ‖eval t x f‖ ≤ weight f := by
  rw [eval,AddMonoidAlgebra.lift_apply']
  unfold weight Finsupp.sum
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro k _
  simpa [norm_mul,phase_norm] using Complex.norm_le_abs_re_add_abs_im (f.coeff k)

def C (z : ℂ) : Poly := algebraMap ℂ Poly z

@[simp] theorem eval_C (t x : ℝ) (z : ℂ) : eval t x (C z)=z := by
  exact (eval t x).commutes z

def defect₀ (v w j c₁ b : Poly) : Poly :=
  C (39/40)+C 3*w^2+C (7/2)*v*j+C (5/4)*v^4+c₁-b^2

def defect₁ (v a₁ b a : Poly) : Poly :=
  C (-(1/40))-C (5/2)*v^2+a₁+C 2*b-a^2

def defectCross (b₁ c b a : Poly) : Poly := b₁+c-b*a

/-- At every pair of phases the true diagonal margin follows from the joint
coefficient norms of the three residual polynomials.  All nine evaluated
fields are real for a conjugate-symmetric Fourier witness. -/
theorem periodic_margin (t x : ℝ) (v w j c b a c₁ b₁ a₁ : Poly)
    {V W J C₀ B A D E F m : ℝ}
    (hv : eval t x v=(V:ℂ)) (hw : eval t x w=(W:ℂ)) (hj : eval t x j=(J:ℂ))
    (hc : eval t x c=(C₀:ℂ)) (hb : eval t x b=(B:ℂ)) (ha : eval t x a=(A:ℂ))
    (hd : eval t x c₁=(D:ℂ)) (he : eval t x b₁=(E:ℂ)) (hf : eval t x a₁=(F:ℂ))
    (slack : m+max (weight (defect₀ v w j c₁ b)) (weight (defect₁ v a₁ b a))+
      weight (defectCross b₁ c b a) ≤ 1/40) :
    m+|riccati01 E C₀ B A| ≤ riccati00 V W J D B ∧
    m+|riccati01 E C₀ B A| ≤ riccati11 V F B A := by
  have q₀ : eval t x (defect₀ v w j c₁ b)=((riccati00 V W J D B-1/40:ℝ):ℂ) := by
    simp [defect₀,hv,hw,hj,hd,hb,riccati00]
    ring
  have q₁ : eval t x (defect₁ v a₁ b a)=((riccati11 V F B A-1/40:ℝ):ℂ) := by
    simp [defect₁,hv,hf,hb,ha,riccati11]
    ring
  have q₂ : eval t x (defectCross b₁ c b a)=((riccati01 E C₀ B A:ℝ):ℂ) := by
    simp [defectCross,he,hc,hb,ha,riccati01]
  have u₀:=eval_bound (defect₀ v w j c₁ b) t x
  have u₁:=eval_bound (defect₁ v a₁ b a) t x
  have u₂:=eval_bound (defectCross b₁ c b a) t x
  rw [q₀,Complex.norm_real,Real.norm_eq_abs] at u₀
  rw [q₁,Complex.norm_real,Real.norm_eq_abs] at u₁
  rw [q₂,Complex.norm_real,Real.norm_eq_abs] at u₂
  constructor
  · linarith only [slack,le_max_left (weight (defect₀ v w j c₁ b)) (weight (defect₁ v a₁ b a)),
      neg_abs_le (riccati00 V W J D B-1/40),u₀,u₂]
  · linarith only [slack,le_max_right (weight (defect₀ v w j c₁ b)) (weight (defect₁ v a₁ b a)),
      neg_abs_le (riccati11 V F B A-1/40),u₁,u₂]

end MigrationGeometry.NormalJacobi.FourierWitness
#print axioms MigrationGeometry.NormalJacobi.FourierWitness.periodic_margin
