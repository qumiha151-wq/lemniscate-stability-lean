import SolitonClassification.Minimum.Witness

/-! # Two lowest energy levels and the sharp minimum -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Turning
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Minimum

open Paired Endpoint Physical

/-- The full set of possible values, with every constant curvature
profile excluded, including the multiply traversed circles. -/
def spectrum : Set ℝ :=
  {e | ∃ (C : ClosedUnitFrenetCurve) (α b u v : ℝ),
    Similarity C α b u v ∧ (∃ r s,C.k r≠C.k s) ∧ C.period*bending C=e}

theorem nonconstant : ∃ r s,lemniscate.k r≠lemniscate.k s := by
  refine ⟨0,BernoulliGeometry.arc (π/2),?_⟩
  simp [lemniscate,BernoulliGeometry.angle_zero,BernoulliGeometry.angle_arc,
    BernoulliGeometry.curvature,BernoulliGeometry.height,BernoulliGeometry.root]

theorem not_round {C : ClosedUnitFrenetCurve} (h : ∃ r s,C.k r≠C.k s) : ¬Round C := by
  obtain ⟨r,s,i⟩ := h
  rintro ⟨K,O,A,_,q,_⟩
  exact i ((q r).trans (q s).symm)

theorem least : IsLeast spectrum (36*π) := by
  refine ⟨⟨lemniscate,15/2,0,0,0,lemniscate_law,nonconstant,lemniscate_product⟩,?_⟩
  rintro x ⟨C,α,b,u,v,h,k,rfl⟩
  exact (minimum_law h (not_round k)).1

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

open Physical Endpoint Paired

theorem minimum_iff {C : ClosedUnitFrenetCurve} {α b u v : ℝ}
    (shape : Similarity C α b u v) :
    C.period*bending C=36*π ↔ b=0 ∧ 0<α ∧ Once C α (-u/α) (-v/α) := by
  constructor
  · intro e
    exact (alternatives C shape e.le).resolve_left (fun q => separation.ne (q.energy.symm.trans e))
  · exact fun i => once_energy i.2.2

theorem low_spectrum {C : ClosedUnitFrenetCurve} {α b u v : ℝ}
    (shape : Similarity C α b u v) :
    (C.period*bending C=4*π^2 ∧ Round C) ∨
    (C.period*bending C=36*π ∧ b=0 ∧ 0<α ∧ Once C α (-u/α) (-v/α)) ∨
    36*π<C.period*bending C := by
  rcases lt_trichotomy (C.period*bending C) (36*π) with h|h|h
  · have q := (strict_circle shape).mp h
    exact Or.inl ⟨q.energy,q⟩
  · exact Or.inr (Or.inl ⟨h,(minimum_iff shape).mp h⟩)
  · exact Or.inr (Or.inr h)

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

open Paired Physical

def unitCircle : ClosedUnitFrenetCurve where
  period := tau
  period_pos := tp
  x := cos
  y := sin
  tx t := -sin t
  ty := cos
  k _ := 1
  v _ := 0
  w _ := 0
  dx := hasDerivAt_cos
  dy := hasDerivAt_sin
  dtx s := (hasDerivAt_sin s).neg.congr_deriv (by ring)
  dty s := by simpa using hasDerivAt_cos s
  dk s := hasDerivAt_const s _
  dv s := hasDerivAt_const s _
  continuous_w := continuous_const
  unit s := by rw [neg_sq,sin_sq_add_cos_sq]
  periodic_x := cos_add_two_pi
  periodic_y := sin_add_two_pi
  periodic_tx := fun s => congrArg Neg.neg (sin_add_two_pi s)
  periodic_ty := cos_add_two_pi
  periodic_k := fun _ => rfl
  periodic_v := fun _ => rfl

theorem circle_law (b : ℝ) : Similarity unitCircle (1/2) b 0 0 := by
  intro s
  rw [unitCircle.positionForce_eq]
  simp only [ClosedUnitFrenetCurve.force,ClosedUnitFrenetCurve.normalSupport,
    ClosedUnitFrenetCurve.tangentSupport,unitCircle]
  linarith only [sin_sq_add_cos_sq s]

theorem circle_product : unitCircle.period*bending unitCircle=4*π^2 := by
  rw [bending,unitCircle.positionCurvature_eq]
  simp only [unitCircle,one_pow,intervalIntegral.integral_const,sub_zero,smul_eq_mul,tau];ring

def all_levels : Set ℝ :=
  {e | ∃ (C : ClosedUnitFrenetCurve) (α b u v : ℝ),Similarity C α b u v ∧ C.period*bending C=e}

/-- The complete intersection with the closed interval, including both witnesses. -/
theorem levels : all_levels ∩ Iic (36*π)={4*π^2,36*π} := by
  ext e
  constructor
  · rintro ⟨⟨C,α,b,u,v,h,rfl⟩,cap⟩
    rcases low_spectrum h with m|m|m
    · exact Or.inl m.1
    · exact Or.inr m.1
    · exact (not_lt_of_ge cap m).elim
  · rintro (rfl|rfl)
    · exact ⟨⟨unitCircle,1/2,0,0,0,circle_law 0,circle_product⟩,separation.le⟩
    · exact ⟨⟨lemniscate,15/2,0,0,0,lemniscate_law,lemniscate_product⟩,mem_Iic.mpr le_rfl⟩

end ClosedSimilarity.Minimum

namespace ClosedSimilarity.Minimum

open Endpoint

/-- First two energy levels of *all* closed free-elastic similarities.
The equation, the observable and the equality class use physical coordinates.
There is no sign restriction on the rotation parameter or the curvature. -/
theorem first_two_levels (C : ClosedUnitFrenetCurve) {α b u v : ℝ}
    (shape : ∀ s,C.positionForce s =
      -α*C.normalSupport s-b*C.tangentSupport s+u*C.ty s-v*C.tx s) :
    let U := C.period*(∫ s in (0:ℝ)..C.period,C.positionCurvature s^2)
    (U=4*π^2 ∧ Round C) ∨
    (U=36*π ∧ b=0 ∧ 0<α ∧ Once C α (-u/α) (-v/α)) ∨ 36*π<U :=
  low_spectrum (C:=C) (α:=α) (b:=b) (u:=u) (v:=v) shape

/-- A minimum over the actual domain of nonconstant-curvature solutions. -/
theorem sharp : IsLeast spectrum (36*π) ∧
    ∃ C : ClosedUnitFrenetCurve, Paired.Similarity C (15/2) 0 0 0 ∧
    (∃ r s,C.k r≠C.k s) ∧ Once C (15/2) 0 0 ∧
    C.period*(∫ s in (0:ℝ)..C.period,C.positionCurvature s^2)=36*π :=
  ⟨least,lemniscate,lemniscate_law,nonconstant,once_lemniscate,lemniscate_product⟩

end ClosedSimilarity.Minimum

#print axioms ClosedSimilarity.Minimum.least
#print axioms ClosedSimilarity.Minimum.minimum_iff
#print axioms ClosedSimilarity.Minimum.low_spectrum
#print axioms ClosedSimilarity.Minimum.circle_law
#print axioms ClosedSimilarity.Minimum.circle_product
#print axioms ClosedSimilarity.Minimum.levels
#print axioms ClosedSimilarity.Minimum.first_two_levels
#print axioms ClosedSimilarity.Minimum.sharp
