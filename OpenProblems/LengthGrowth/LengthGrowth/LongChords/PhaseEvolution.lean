import LengthGrowth.LongChords.PhaseShape

/-! # Conservation and rigidity of the phase coordinate -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Similarity

open Coordinate
def current (q : ℝ×ℝ → ℝ) (d t s : ℝ) := speed q t s/(d*den q t s)

structure Evolution (Y : Shape) where
  J : Set ℝ
  op : IsOpen J
  con : IsPreconnected J
  P : ℝ
  q : ℝ×ℝ → ℝ
  smooth : ∀ t∈J, ∀ s,ContDiffAt ℝ 2 q (t,s)
  lift : ∀ t∈J, ∀ s,q (t,s+Y.L)=q (t,s)+P
  pos : ∀ t∈J, ∀ s,0<den q t s
  A : ℝ → ℝ
  B : ℝ → ℝ
  rate : ℝ → ℝ
  dA : ∀ t∈J, DifferentiableAt ℝ A t
  dB : ∀ t∈J, DifferentiableAt ℝ B t
  rp : ∀ t∈J, 0<rate t
  normal : ∀ t∈J, Y.Normal (A t) (B t) (fun s => den q t s^2)
  tangent : ∀ t∈J, ∀ s, den q t s*deriv (den q t) s + Y.along (A t) (B t) s =
    current q (rate t) t s

namespace Evolution
variable {Y : Shape} (E : Evolution Y)

theorem diff (h : t∈E.J) : Differentiable ℝ (den E.q t) :=
  fun s => (dx (pq (E.smooth t h s))).differentiableAt

theorem curved (h : t∈E.J) : ∀ s, Y.κ s ≠ 0 :=
  (E.normal t h).curved (fun s => sq_pos_of_pos (E.pos t h s)) ((E.diff h).continuous.pow 2)

theorem drift_per (h : t∈E.J) : Function.Periodic (speed E.q t) Y.L := by
  intro s
  have u := dt ((E.smooth t h (s+Y.L)).differentiableAt (by norm_num))
  have v := dt ((E.smooth t h s).differentiableAt (by norm_num))
  apply u.unique
  apply (v.add_const E.P).congr_of_eventuallyEq
  filter_upwards [E.op.mem_nhds h] with x hx
  exact E.lift x hx s

def frame (k : ∀ s,Y.κ s≠0) : Frame := ⟨Y.L,Y.lp,Y.h,Y.g,Y.κ,k⟩

def atTime (k : ∀ s,Y.κ s≠0) (h : t∈E.J) : Slice (frame k) where
  A := E.A t
  B := E.B t
  F s := den E.q t s^2
  C := current E.q (E.rate t) t
  pf s := by simp only [frame,period (E.smooth t h) (E.lift t h) s]
  pc s := by
    change current E.q (E.rate t) t (s+Y.L)=_
    rw [current,current,E.drift_per h s,period (E.smooth t h) (E.lift t h) s]
  df := (E.diff h).pow 2
  dc s := (dx (pt (E.smooth t h s))).differentiableAt.div
    (((E.diff h) s).const_mul _) (mul_ne_zero (E.rp t h).ne' (E.pos t h s).ne')
  normal s := by
    have d := E.normal t h s
    simp only [frame,Shape.support] at d ⊢
    linarith only [d]
  tangent s := by
    have d := E.tangent t h s
    simp only [frame,Shape.along] at d ⊢
    rw [((((E.diff h) s).hasDerivAt).fun_pow 2).deriv]
    norm_num
    linarith only [d]

end Evolution
end Similarity

end

/-! ## Differentiating the normal equation supplies the quadratic constraint -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Similarity

open Coordinate
namespace Evolution
variable {Y : Shape} (E : Evolution Y) (k : ∀ s, Y.κ s≠0)

theorem flux_eq (h : t∈E.J) :
    speed E.q t = fun s => E.rate t*den E.q t s*(E.atTime k h).C s := by
  funext s
  change speed E.q t s=E.rate t*den E.q t s*current E.q (E.rate t) t s
  unfold current
  rw [mul_div_cancel₀ _ (mul_ne_zero (E.rp t h).ne' (E.pos _ h s).ne')]

theorem square_deriv (h : t∈E.J) (s : ℝ) :
    HasDerivAt (fun r => den E.q r s^2) (E.rate t*(E.atTime k h).weight s) t := by
  have dn := (E.diff h s).hasDerivAt
  have d := (E.atTime k h).dc s
  apply ((mixed (E.smooth t h s)).fun_pow 2).congr_deriv
  have j : deriv (E.atTime k h).F s=2*den E.q t s*deriv (den E.q t) s := by
    change deriv (fun x => den E.q t x^2) s=_
    rw [(dn.fun_pow 2).deriv];norm_num
  rw [Slice.weight,j,E.flux_eq k h,((dn.const_mul (E.rate t)).fun_mul d.hasDerivAt).deriv]
  change _=E.rate t*(2*den E.q t s*deriv (den E.q t) s*(E.atTime k h).C s+
    2*(den E.q t s)^2*deriv (E.atTime k h).C s)
  norm_num
  ring

theorem admissible (h : t∈E.J) : (E.atTime k h).Admissible := by
  refine ⟨-deriv E.A t/E.rate t,-deriv E.B t/E.rate t,fun s => ?_⟩
  let f (r) := Y.κ s*den E.q r s^2+(E.A r*Y.h s+E.B r*Y.g s)
  have df : HasDerivAt f 0 t := by
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [E.op.mem_nhds h] with x hx
    exact E.normal x hx s
  have z := df.unique (((E.square_deriv k h s).const_mul (Y.κ s)).add
    (((E.dA _ h).hasDerivAt.mul_const (Y.h s)).add ((E.dB _ h).hasDerivAt.mul_const (Y.g s))))
  change Y.κ s*(E.atTime k h).weight s = -deriv E.A t/E.rate t*Y.h s+
    -deriv E.B t/E.rate t*Y.g s
  have := E.rp t h
  field_simp
  linarith only [z]
end Evolution
end Similarity

end

/-! ## Conservation of a phase period rules out redistribution -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Similarity

open Coordinate
namespace Evolution
variable {Y : Shape} (E : Evolution Y)

theorem freeze (x : a∈E.J) (y : b∈E.J) : den E.q a=den E.q b := by
  classical
  let k := E.curved x
  let θ : ℝ → Slice (frame k) := fun r => if h : r∈E.J then E.atTime k h else E.atTime k x
  have applyAt (r) (h : r∈E.J) : θ r=E.atTime k h := dif_pos h
  have i0 : ContinuousOn (fun r => den E.q r 0^2) E.J :=
    fun r h => ((mixed (E.smooth r h 0)).fun_pow 2).continuousAt.continuousWithinAt
  refine Slice.fixed_density (θ:=θ) E.con x y E.pos (fun t h => (E.diff h).continuous)
    (fun t h s => ?_) (fun t h => ?_) ?_ ?_ ?_ ?_
  · rw [applyAt t h];rfl
  · rw [applyAt t h];exact E.admissible k h
  · apply (show ContinuousOn E.A E.J from fun t h => (E.dA _ h).continuousAt.continuousWithinAt).congr
    intro t h;dsimp only;rw [applyAt t h];rfl
  · apply (show ContinuousOn E.B E.J from fun t h => (E.dB _ h).continuousAt.continuousWithinAt).congr
    intro t h;dsimp only;rw [applyAt t h];rfl
  · apply i0.congr
    intro t h;dsimp only;rw [applyAt t h];rfl
  · exact (mass (E.smooth _ x) (E.lift _ x)).trans (mass (E.smooth _ y) (E.lift _ y)).symm

theorem seam (x : a∈E.J) (y : b∈E.J) (s : ℝ) :
    E.q (a,s)=E.q (b,s)+(E.q (a,0)-E.q (b,0)) := by
  let f (s) := E.q (a,s)-E.q (b,s)
  have d (s) : HasDerivAt f 0 s := by
    apply ((dx ((E.smooth a x s).differentiableAt (by norm_num))).sub
      (dx ((E.smooth b y s).differentiableAt (by norm_num)))).congr_deriv
    exact sub_eq_zero.mpr (congrFun (E.freeze x y) s)
  have q := is_const_of_deriv_eq_zero (f:=f) (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) s 0
  unfold f at q;linarith only [q]

theorem drift (h : t∈E.J) (s : ℝ) : speed E.q t s=speed E.q t 0 := by
  apply (dt ((E.smooth t h s).differentiableAt (by norm_num))).unique
  apply (((dt ((E.smooth t h 0).differentiableAt (by norm_num))).sub_const (E.q (t,0))).const_add
    (E.q (t,s))).congr_of_eventuallyEq
  filter_upwards [E.op.mem_nhds h] with r hr
  exact E.seam hr h s

theorem flux (h : t∈E.J) (s : ℝ) :
    den E.q t s*(den E.q t s*deriv (den E.q t) s+Y.along (E.A t) (E.B t) s) =
    speed E.q t 0/E.rate t := by
  rw [E.tangent t h s,current,E.drift h s]
  have := E.rp t h
  have := E.pos t h s
  field_simp
end Evolution
end Similarity

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Similarity.Evolution.curved
#print axioms LengthGrowth.LongChords.Similarity.Evolution.admissible
#print axioms LengthGrowth.LongChords.Similarity.Evolution.freeze
#print axioms LengthGrowth.LongChords.Similarity.Evolution.flux
