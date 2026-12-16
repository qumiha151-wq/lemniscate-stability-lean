import SolitonClassification.MomentTangent
import Mathlib.Topology.Algebra.Module.Cardinality

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Images

theorem independent {v w : ℂ} (h : det v w≠0) {a b : ℝ} (q : a • v=b • w) :
    a=0 ∧ b=0 := by
  rw [Complex.real_smul,Complex.real_smul] at q
  have x := congrArg Complex.re q
  have y := congrArg Complex.im q
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.mul_im,add_zero] at x y
  have A : a*det v w=0 := by unfold det;linear_combination w.im*x - w.re*y
  have B : b*det v w=0 := by unfold det;linear_combination v.im*x - v.re*y
  exact ⟨(mul_eq_zero.mp A).resolve_right h,(mul_eq_zero.mp B).resolve_right h⟩

variable (c : ClosedUnitFrenetCurve)

def crossings : Set (ℝ × ℝ) :=
  {p | pos c p.1=pos c p.2 ∧ det (tangent c p.1) (tangent c p.2)≠0}

theorem isolated : DiscreteTopology (crossings c) := by
  apply discreteTopology_subtype_iff'.mpr
  rintro ⟨s,r⟩ ⟨k,h⟩
  let G := fun p : ℝ × ℝ => det (dslope (pos c) s p.1) (dslope (pos c) r p.2)
  have g : ContinuousAt G (s,r) := by
    have a := (continuousAt_dslope_same.mpr (pos_rate c s).differentiableAt)
    have b := (continuousAt_dslope_same.mpr (pos_rate c r).differentiableAt)
    exact det_cont.continuousAt.comp
      ((a.comp (x:=(s,r)) continuousAt_fst).prodMk_nhds (b.comp continuousAt_snd))
  have a : G (s,r) ≠ 0 := by
    simp only [G,dslope_same,(pos_rate c s).deriv,(pos_rate c r).deriv]
    exact h
  obtain ⟨V,v,o,d⟩ := mem_nhds_iff.mp (g.eventually_ne a)
  refine ⟨V,o,?_⟩
  ext ⟨x,y⟩
  constructor
  · rintro ⟨u,w⟩
    have e : (x-s) • dslope (pos c) s x = (y-r) • dslope (pos c) r y := by
      rw [sub_smul_dslope,sub_smul_dslope]
      exact congrArg₂ (·-·) w.1 k
    obtain ⟨b,f⟩ := independent (v u) e
    exact Prod.ext (sub_eq_zero.mp b) (sub_eq_zero.mp f)
  · intro u
    rw [mem_singleton_iff] at u
    rw [u]
    exact ⟨d,k,h⟩

def RegularFibre (s : ℝ) : Prop :=
  ∀ r, pos c s=pos c r → det (tangent c s) (tangent c r)=0

theorem generic_dense : Dense {s | RegularFibre c s} := by
  let := isolated c
  have d : (crossings c).Countable :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  apply ((d.image Prod.fst).dense_compl ℝ).mono
  intro s n r k
  by_contra e
  exact n ⟨(s,r),⟨k,e⟩,rfl⟩

end Images

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Images.isolated
#print axioms ClosedSimilarity.ShapeMoments.Images.generic_dense
