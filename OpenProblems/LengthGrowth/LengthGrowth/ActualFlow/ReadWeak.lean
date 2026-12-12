import LengthGrowth.ActualFlow.ReadTime
import LengthGrowth.ActualFlow.ReadReal
import LengthGrowth.ActualFlow.ReadSlope

/-! Real weak derivatives with the spatial boundary conditions read as
traces. The two highest continuous spatial primitives are needed only
for almost every time, not as jointly continuous functions of time. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}


structure ReadSlice (L : ℝ) (J : Fin 5 → ℝ → ℝ) : Prop where
  c₀ : Continuous (J 0)
  c₁ : Continuous (J 1)
  c₂ : Continuous (J 2)
  c₃ : Continuous (J 3)
  d₀ : ∀ x, HasDerivAt (J 0) (J 1 x) x
  d₁ : ∀ x ∈ Ioo 0 L, HasDerivAt (J 1) (J 2 x) x
  d₂ : ∀ x, HasDerivAt (J 2) (J 3 x) x
  d₃ : ∀ᵐ x ∂endMeasure L, HasDerivAt (J 3) (J 4 x) x
  ac : AbsolutelyContinuousOnInterval (J 3) 0 L
  mem : MemLp (J 4) 2 (endMeasure L)
  boundary : J 0 0 = 0 ∧ J 2 0 = 0 ∧ J 1 L = 0 ∧ J 3 L = 0

structure ReadSolution (R ω : ℝ) (J : ℝ → Fin 5 → ℝ → ℝ) (q : ℝ → ℝ → ℝ) : Prop where
  field : ∀ i, Measurable (Function.uncurry (fun t x => J t i x))
  time : Measurable (Function.uncurry q)
  c₀ : Continuous (Function.uncurry (fun t x => J t 0 x))
  c₁ : Continuous (Function.uncurry (fun t x => J t 1 x))
  space : ∀ᵐ t ∂half, ReadSlice (lengthAt R ω t) (J t)
  mem : ∀ t, MemLp (q t) 2 (endMeasure (lengthAt R ω t))
  weak : unweighted R ω (fun t x => J t 0 x) q

namespace Response

variable (P : Response a R η C K ρ k w v)

theorem read_solution (m : Modes R M N a.w η w v) (hR : 1 ≤ R) (hw : 0 ≤ a.w)
    (g : Forcing) : ReadSolution R a.w (P.pathJet g) (P.dot g) := by
  refine ⟨P.pathJet_meas m g,P.dot_meas m g,P.path_cont m g 0,P.path_cont m g 1,?_,
    P.dot_mem m g,P.read_time m hR hw g⟩
  filter_upwards [half_pos,P.path_second m g] with t ht hd
  have hu := P.path_ends m hR hw g ht.le
  have hv := P.upper_ends m hR hw g ht.le
  exact ⟨(P.path_cont m g 0).uncurry_left t,(P.path_cont m g 1).uncurry_left t,
    P.upper_cont m g 0 t,P.upper_cont m g 1 t,P.path_deriv m g t,hd,
    P.upper_deriv m g t,P.fourth_deriv m hR hw g t,P.third_ac m hR hw g t,
    P.fourth_mem m g t,hu.1,hv.1,hu.2,hv.2⟩

end Response

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.read_solution
