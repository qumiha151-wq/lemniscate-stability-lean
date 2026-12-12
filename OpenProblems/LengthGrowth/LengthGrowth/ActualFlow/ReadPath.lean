import LengthGrowth.ActualFlow.ReadBound

/-! A criterion for the corrected response to enter the length solver.
The spatial amplitude condition is derived from the two L² bounds. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}

variable {D : ℝ}

def readAmount (R K M N C : ℝ) (k : ℝ → ℝ) (g : Forcing) :=
  readCost K M N C * (‖g‖ + |position R k| / Real.sqrt R)

theorem ReadBounds.cost_pos {ω : ℝ} (h : ReadBounds R M N ω η w v) (hK : 0 < K) (C : ℝ) :
    0 < readCost K M N C := mul_pos (by positivity) (h.positive C)

theorem ReadBounds.nonneg {ω : ℝ} (h : ReadBounds R M N ω η w v) (hK : 0 < K)
    (C : ℝ) (k : ℝ → ℝ) (g : Forcing) : 0 ≤ readAmount R K M N C k g :=
  mul_nonneg (h.cost_pos hK C).le (by positivity)

namespace Response

variable (P : Response a R η C K ρ k w v)

theorem path_point (h : ReadBounds R M N a.w η w v) (g : Forcing)
    (hg : smallForce R ρ g) {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ Icc 0 (lengthAt R a.w t)) :
    |P.path g 0 t x| ≤ readAmount R K M N C k g * Real.exp (-η*t) := by
  have hl := zero_le_one.trans (h.long.trans (length_min h.forward R t))
  exact (read_sobolev hl ((P.path_cont h.modes g 0).uncurry_left t).continuousOn
    ((P.path_cont h.modes g 1).uncurry_left t).continuousOn
    (fun y _ => P.path_deriv h.modes g t y)
    (Or.inl (P.path_ends h.modes h.long h.forward g ht).1) hx).trans
      (P.path_size h g hg ht)

theorem path_point_lip (h : ReadBounds R M N a.w η w v) (g j : Forcing)
    (hg : smallForce R ρ g) (hj : smallForce R ρ j)
    {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ Icc 0 (lengthAt R a.w t)) :
    |P.path g 0 t x - P.path j 0 t x| ≤ readCost K M N C * ‖g-j‖ * Real.exp (-η*t) := by
  have hl := zero_le_one.trans (h.long.trans (length_min h.forward R t))
  have hc (i : Fin 2) := ((P.path_cont h.modes g i).uncurry_left t).sub
    ((P.path_cont h.modes j i).uncurry_left t)
  have he : (P.path g 0 t - P.path j 0 t) 0 = 0 := by
    rw [Pi.sub_apply,(P.path_ends h.modes h.long h.forward g ht).1,
      (P.path_ends h.modes h.long h.forward j ht).1,sub_zero]
  exact (read_sobolev hl (hc 0).continuousOn (hc 1).continuousOn
    (fun y _ => (P.path_deriv h.modes g t y).sub (P.path_deriv h.modes j t y))
    (Or.inl he) hx).trans (P.path_lip h g j hg hj ht)

theorem path_slice (h : ReadBounds R M N a.w η w v) (hη : 0 < η)
    (g : Forcing) (hg : smallForce R ρ g) (hp : readAmount R K M N C k g ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) : EndSlice (lengthAt R a.w t) (P.path g 0 t) (P.path g 1 t) := by
  have he := (P.path_ends h.modes h.long h.forward g ht).2
  refine ⟨((P.path_cont h.modes g 0).uncurry_left t).continuousOn,
    read_mem ((P.path_cont h.modes g 1).uncurry_left t) _,
    Eventually.of_forall (P.path_deriv h.modes g t),
    (P.path_deriv h.modes g t _).congr_deriv he,?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := lengthAt R a.w t))]
    with x hx
  refine (P.path_point h g hg ht (Ioc_subset_Icc_self hx)).trans ?_
  exact (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans (by
    rw [one_mul,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) ht)

theorem end_path (h : ReadBounds R M N a.w η w v) (hη : 0 < η)
    (g : Forcing) (hg : smallForce R ρ g) (hp : readAmount R K M N C k g ≤ 1) :
    EndPath a R η (readAmount R K M N C k g) (P.path g 0) (P.path g 1) :=
  ⟨(P.path_cont h.modes g 0).measurable,(P.path_cont h.modes g 1).measurable,
    half_pos.mono fun _ ht => P.path_slice h hη g hg hp ht.le,
    half_pos.mono fun _ ht => P.path_size h g hg ht.le⟩

end Response

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.end_path
#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.path_point_lip
