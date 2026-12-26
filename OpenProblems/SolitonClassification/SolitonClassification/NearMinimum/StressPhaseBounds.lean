import SolitonClassification.NearMinimum.VanishingHalfLoad

/-! # Uniform comparison of cube-root phase and square-root stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {l : Launch} {σ t a b x y T M H C D : ℝ} {F : ℝ → ℝ} {v : Vector4}



variable {S K L U R Z : ℝ}

theorem Clear.one (c : Clear M H l x) : 1≤root (l.curve x) := by
  nlinarith only [positive c.band.pos,root_sq (l.curve x),c.large,c.size]

theorem Clear.grad (c : Clear M H l x) : |-(l.curve x 2)*Frame.slope (l.curve x)|≤M := by
  obtain ⟨i,_,_,k,_⟩ := force_bounds (by linarith only [c.size]) c.band.pos c.band.sq
  rw [abs_mul,abs_neg]
  exact (mul_le_mul i k (abs_nonneg _) (by linarith only [c.size])).trans_eq (mul_one _)

namespace Stretch
variable (h : Stretch M H l σ a b F)
include h

theorem driven_eq : Solves (driven l.drive (l.drive*(l.b/l.a))) l.curve := by
  have r := h.lift.real
  have i : l.drive*(l.b/l.a)=l.torque := by
    unfold Launch.drive Launch.b Launch.torque
    field_simp
  rw [i]
  exact l.driven_law

theorem compare_mag (i : x∈Icc a b) (j : y∈Icc a x) :
    mag (l.curve y)≤(1+M*H)*mag (l.curve x) := by
  have d := Ray.travel (f:=fun t => mag (l.curve t)) (C:=M) j.2 (by
    intro t k
    have c := h.clear t ⟨j.1.trans k.1,k.2.trans i.2⟩
    exact ⟨_,dMag h.driven_eq c.band.pos,c.grad⟩)
  have g : x-y≤H*mag (l.curve x) := by linarith only [(h.clear x i).linear,j.1,h.late]
  linarith only [(abs_le.mp d).1,mul_le_mul_of_nonneg_left g (by linarith only [h.size] : 0≤M)]

theorem compare_root (i : x∈Icc a b) (j : y∈Icc a x) :
    root (l.curve y)≤(1+M*H)*root (l.curve x) := by
  have d := mul_pos (by linarith only [h.size] : 0<M) h.pos
  have v := positive (h.clear x i).band.pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,root_sq,root_sq]
  exact (h.compare_mag i j).trans (mul_le_mul_of_nonneg_right
    (by nlinarith only [d,sq_nonneg (M*H)]) (mag0 _))

end Stretch
end Cubic

end

/-! ## The phase and the cube of the square root of stress control each other -/

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {l : Launch} {σ t a b x y T M H C D : ℝ} {F : ℝ → ℝ} {v : Vector4}



variable {S K L U R Z : ℝ}

namespace Stretch
variable (h : Stretch M H l σ a b F)
include h

theorem phase_bound (i : x∈Icc a b) :
    F x-F a≤2*(1+M*H)*H*root (l.curve x)^3 := by
  have d := Ray.travel (f:=F) (C:=2*(1+M*H)*root (l.curve x)) i.1 (by
    intro t j
    have k := Icc_subset_Icc_right i.2 j
    refine ⟨_,h.lift.derivative _ (h.fast.expand k),?_⟩
    rw [abs_of_pos (h.fast.rate k),mul_assoc]
    exact (h.clear t k).speed.2.trans (mul_le_mul_of_nonneg_left (h.compare_root i j) two_pos.le))
  have c := h.clear x i
  have p := positive c.band.pos
  have u := h.pos
  have m : 0<M := by linarith only [h.size]
  have j : x-a≤H*root (l.curve x)^2 := by rw [root_sq];linarith only [c.linear,h.late]
  exact (abs_le.mp d).2.trans ((mul_le_mul_of_nonneg_left j (by positivity)).trans_eq (by ring))

theorem cube_bound (i : x∈Icc a b) :
    root (l.curve x)^3-root (l.curve a)^3≤6*M*(F x-F a) := by
  have m : 0<M := by linarith only [h.size]
  have d := Ray.falls (f:=fun t => root (l.curve t)^3-6*M*F t) i.1 (by
    intro t j
    have k := Icc_subset_Icc_right i.2 j
    have c := h.clear t k
    have p := positive c.band.pos
    refine ⟨_,((dRoot h.driven_eq c.band.pos).pow 3).sub
      ((h.lift.derivative _ (h.fast.expand k)).const_mul (6*M)),?_⟩
    rw [sub_nonpos]
    norm_num only [Nat.cast_ofNat,show 3-1=2 from rfl]
    calc
      _ = (3/2)*root (l.curve t)*(-l.curve t 2*Frame.slope (l.curve t)) := by field_simp
      _ ≤ (3/2)*root (l.curve t)*M :=
        mul_le_mul_of_nonneg_left (abs_le.mp c.grad).2 (by positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left c.speed.1 m.le])
  linarith only [d]

end Stretch
end Cubic

end

/-! ## Elementary division of the two cubic inequalities -/

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {l : Launch} {σ t a b x y T M H C D : ℝ} {F : ℝ → ℝ} {v : Vector4}



variable {S K L U R Z : ℝ}

def ampLimit (M D : ℝ) := max 1 (D+6*M*(1+D))
def invLimit (M H D : ℝ) := max 1 (2*(D+2*(1+M*H)*H))

theorem divide_cube (i : 1≤x) (k : y^3≤C*x^3) :
    y/x≤max 1 C := by
  have p : 0<x := by linarith
  have m := le_max_left (1:ℝ) C
  have g : C≤(max 1 C)^3 :=
    (le_max_right ..).trans (le_self_pow₀ m (by decide : 3≠0))
  rw [div_le_iff₀ p]
  apply le_of_pow_le_pow_left₀ (by decide : 3≠0) (by positivity)
  rw [mul_pow]
  exact k.trans (mul_le_mul_of_nonneg_right g (by positivity))

theorem upper_amp (m : 0<M) (d : 0<D) (u : 1≤t) (k : y^3≤D)
    (z : |b-crest|≤D) (h : x^3-y^3≤6*M*(raw t-b)) : x/t≤ampLimit M D := by
  apply divide_cube u
  have g := le_self_pow₀ u (by decide : 3≠0)
  have r : t^3/√2≤t^3 := div_le_self (by linarith) (Real.one_le_sqrt.mpr (by norm_num))
  have l : raw t-b≤(1+D)*t^3 := by
    unfold raw
    linarith only [r,(abs_le.mp z).1,mul_le_mul_of_nonneg_left (u.trans g) d.le]
  linarith only [h,k,mul_le_mul_of_nonneg_left l m.le,
    mul_le_mul_of_nonneg_left (u.trans g) d.le]

theorem lower_amp (d : 0<D) (u : 1≤t) (j : 1≤x)  (z : |b-crest|≤D)
    (h : raw t-b≤2*(1+M*H)*H*x^3) : (x/t)⁻¹≤ invLimit M H D := by
  rw [inv_div]
  apply divide_cube j
  have g := le_self_pow₀ j (by decide : 3≠0)
  have r : t^3/2≤t^3/√2 := div_le_div_of_nonneg_left
    (pow_nonneg (zero_le_one.trans u) 3) (by positivity)
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  unfold raw at h
  linarith only [r,h,(abs_le.mp z).2,mul_le_mul_of_nonneg_left (j.trans g) d.le]

end Cubic

end

/-! ## Amplitudes stay in a fixed compact subinterval on both charts -/

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {l : Launch} {σ t a b x y T M H C D : ℝ} {F : ℝ → ℝ} {v : Vector4}



variable {S K L U R Z : ℝ}

structure Prepared (D : ℝ) (l : Launch) (a : ℝ) (F : ℝ → ℝ) : Prop where
  size : 0<D
  start : root (l.curve a)^3≤D
  phase : |F a-crest|≤D
  real : 1/2≤l.a
  power : 1/2≤l.P
  pitch : |l.B|≤D

namespace Stretch
variable (h : Stretch M H l σ a b F)
include h

theorem amplitudes (v : Prepared D l a F) (u : 1≤t) (i : x∈Icc a b) (j : F x=raw t) :
    |root (l.curve x)/t|≤ampLimit M D ∧
    (root (l.curve x)/t)⁻¹≤ invLimit M H D := by
  have l₀ := h.cube_bound i
  have l₁ := h.phase_bound i
  rw [j] at l₀ l₁
  have m := (h.clear x i).one
  rw [abs_of_nonneg (div_nonneg (zero_le_one.trans m) (zero_le_one.trans u))]
  exact ⟨upper_amp (by linarith only [h.size]) v.size u v.start v.phase l₀,
    lower_amp v.size u m v.phase l₁⟩

end Stretch
end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Clear.grad
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Stretch.compare_root
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Stretch.phase_bound
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Stretch.cube_bound
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.upper_amp
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.lower_amp
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Stretch.amplitudes
