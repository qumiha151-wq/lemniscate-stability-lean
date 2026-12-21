import LengthGrowth.TwoEnds.RealPrimitive

/-! # The full equality for real loads, without projecting the output equation -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ}


open Cut
variable {M : ArmModel a}

theorem real_path {g : Forcing} (e : realLoad g = g) :
    ∀ᵐ t ∂half, RealOnHalf (g t) := by
  have k := realLoad_ae g
  rw [e] at k
  filter_upwards [k] with t ht
  have p := realH_ae (g t)
  rw [← ht] at p
  filter_upwards [p] with x hx
  exact Complex.conj_eq_iff_re.mpr hx.symm

def ArmEquality (a : Profile) (l : ℝ) (g : Forcing) (Y : Fields) : Prop :=
  ∀ᵐ t ∂half, ∀ᵐ x ∂half, x < lengthAt l a.w t →
    Y.2 t x - (applyJet (-a.w) (fun i => Y.1 i t x) +
      exactPart a (lengthAt l a.w t) (lowField Y.1 t) x) = g t x

theorem TruncatedArm.equality {g : Forcing} {Y : Fields}
    (h : TruncatedArm a l g Y) (p : ArmRegular l a.w η Y) (b : realLoad g = g) :
    ArmEquality a l g Y := by
  filter_upwards [h,real_path b,real_path p.realTime,
    ae_all_iff.mpr (fun i => real_path (p.realSpace i))] with t u v r k
  have e (i : Fin 3) : RealOnHalf (lowField Y.1 t i) := k (lowIndex i)
  filter_upwards [u,v,r,ae_all_iff.mpr k,real_exact e a (lengthAt l a.w t)]
    with x hx hv hr hk he j
  have eq := hx j
  have z : conj (Y.2 t x - (applyJet (-a.w) (fun i => Y.1 i t x) +
      exactPart a (lengthAt l a.w t) (lowField Y.1 t) x)) =
      Y.2 t x - (applyJet (-a.w) (fun i => Y.1 i t x) +
      exactPart a (lengthAt l a.w t) (lowField Y.1 t) x) := by
    simp only [applyJet,map_add,map_sub,map_mul,map_div₀,map_neg,map_ofNat,
      Complex.conj_ofReal,he,hr,hk]
  exact (Complex.conj_eq_iff_re.mp z).symm.trans
    ((congrArg Complex.ofReal eq).trans (Complex.conj_eq_iff_re.mp hv))

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.TruncatedArm.equality
