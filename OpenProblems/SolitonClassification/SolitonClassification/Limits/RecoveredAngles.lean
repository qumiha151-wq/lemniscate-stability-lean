import SolitonClassification.Limits.HeadingContrast

/-! # Recover the angle variation from the two body paths alone -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Response
open Averaging

def record (r : ℝ) (k : Forcing) (z : ℝ → Body) (t : ℝ) : Input :=
  ((z t,turn r z t),k)

theorem record_c (r : ℝ) (k : Forcing) {z : ℝ → Body} (b : Continuous z) :
    Continuous (record r k z) :=
  (b.prodMk (turn_c r b)).prodMk continuous_const

variable {q : ℝ} {r c : ℕ → ℝ} {z y : ℕ → ℝ → Body}
    {k : ℕ → Forcing} {D : ℝ → Phased.State}
    (a : Tendsto r atTop atTop) (b : ∀ n, Continuous (z n))
    (d : ∀ t, Tendsto (fun p => z p.1 p.2) (focus t) (𝓝 (rest q)))

include a b d

theorem record_limit (s : Tendsto k atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun p => record (r p.1) (k p.1) (z p.1) p.2)
      (focus x) (𝓝 (base q (heading q x))) :=
  ((d x).prodMk_nhds (turn_limit a b d x)).prodMk_nhds (s.comp tendsto_fst)

theorem record_gap (k : ℕ → Forcing) (i : ∀ n, Continuous (y n))
    (j : ∀ t, Tendsto (fun p => y p.1 p.2) (focus t) (𝓝 (rest q)))
    (h : ∀ t, Tendsto (fun p => c p.1 • (z p.1 p.2-y p.1 p.2)) (focus t)
      (𝓝 (tangent q (D t)))) :
    ∃ ν : ℝ → ℝ, ∀ t, Tendsto (fun p => c p.1 •
      (record (r p.1) (k p.1) (z p.1) p.2-record (r p.1) (k p.1) (y p.1) p.2))
        (focus t) (𝓝 (lift q (D t) (ν t))) := by
  have v (x : ℝ) := scaled (twist_cd.contDiffAt.hasStrictFDerivAt (by norm_num))
    (d x) (j x) (h x)
  let u := fun t => fderiv ℝ twist (rest q) (tangent q (D t))
  refine ⟨cumulative (fun t => avg (u t)),fun t => ?_⟩
  have l := primitive_limit (F:=u) (f:=fun n t => c n • (twist (z n t)-twist (y n t))) a
    (fun n => ((twist_cd.continuous.comp (b n)).sub
      (twist_cd.continuous.comp (i n))).const_smul (c n)) v t
  simp_rw [fun n => difference (r n) (c n) (b n) (i n)] at l
  refine (((h t).prodMk_nhds l).prodMk_nhds (tendsto_const_nhds (x:=(0:Forcing)))).congr
    fun p => ?_
  simp only [record,Prod.mk_sub_mk,sub_self,Prod.smul_mk,smul_zero,smul_eq_mul]

end Response

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Response.record_limit
#print axioms ClosedSimilarity.Limits.Selected.Response.record_gap
