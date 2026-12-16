import SolitonClassification.MomentSlices

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Images

abbrev Packet := ℝ × ℂ × ℂ

def rescale (q : Packet) := ‖q‖⁻¹ • q

def data (t : ℕ → ℝ) (a b : ℕ → ℂ) (n : ℕ) : Packet :=
  (t n, a n - 1, b n)

def direction (t : ℕ → ℝ) (a b : ℕ → ℂ) : ℕ → Packet :=
  rescale ∘ data t a b

theorem direction_subseq {t : ℕ → ℝ} (p : ∀ n, 0<t n) (a b : ℕ → ℂ) :
    ∃ (φ : ℕ → ℕ) (d : Packet), StrictMono φ ∧ ‖d‖=1 ∧
      Tendsto (direction (t ∘ φ) (a ∘ φ) (b ∘ φ)) atTop (𝓝 d) := by
  have v (n) : direction t a b n ∈ Metric.sphere (0:Packet) 1 := by
    have e : data t a b n ≠ 0 := fun z =>
      (p n).ne' (show t n=0 from congrArg Prod.fst z)
    rw [Metric.mem_sphere,dist_zero_right,direction,Function.comp_apply,rescale,norm_smul,
      norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)]
  obtain ⟨d,k,φ,m,h⟩ := (isCompact_sphere (0:Packet) 1).tendsto_subseq v
  rw [Metric.mem_sphere,dist_zero_right] at k
  exact ⟨φ,d,m,k,h⟩

/-- The chord has exactly zero determinant before taking limits.
Its length relative to time need not have a limit. -/
theorem chord {Z : ℝ → ℂ} {s r : ℝ} {Y z a b : ℂ} {t : ℝ}
    (nt : 0<t) (u : Z s=z) (e : Y=a*Z r+b) (R : ℝ) :
    det (a*dslope Z s r)
      ((R*t) • ((t⁻¹:ℝ) • (Y-z)) - ((R • (a-1))*z + R • b)) = 0 := by
  apply parallel _ _ (R*(r-s))
  rw [smul_smul,mul_assoc,mul_inv_cancel₀ nt.ne',mul_one]
  rw [mul_smul,←mul_smul_comm,sub_smul_dslope,u,e]
  simp only [Complex.real_smul]
  ring

end Images

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Images.direction_subseq
#print axioms ClosedSimilarity.ShapeMoments.Images.chord
