import LengthGrowth.LongChords.PhaseContinuity

/-! # Recovery of physical time from its moving part -/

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
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Transport
variable {Δ m₀ : ℝ} {τ m M H : ℝ → ℝ} {G : Set ℝ}

structure Scale (T : ℝ) (τ : ℝ → ℝ) : Prop where
  span : 0<T
  start : τ 0=0
  finish : τ 1=T
  ac : AbsolutelyContinuousOnInterval τ 0 1
  ordered : MonotoneOn τ (Icc 0 1)

def Moving (τ : ℝ → ℝ) (G : Set ℝ) : Prop :=
  ∀ᵐ t,t∈Ioo 0 1 → 0<deriv τ t → t∈G

variable (z₁ : Scale T τ)
include z₁

theorem Scale.cont : ContinuousOn τ (Icc 0 1) := by
  simpa only [uIcc_of_le zero_le_one] using z₁.ac.continuousOn

theorem Scale.onto (i : x∈Icc 0 T) : ∃ s∈Icc 0 1,τ s=x := by
  apply intermediate_value_Icc zero_le_one z₁.cont
  rwa [z₁.start,z₁.finish]

theorem Scale.some (q : Moving τ G) (i : s∈Icc 0 1) (j : t∈Icc 0 1)
    (h : τ s<τ t) : ∃ x∈Ioo s t,x∈G := by
  have k : s<t := lt_of_not_ge fun l => h.not_ge (z₁.ordered j i l)
  have n := z₁.ac.mono (show uIcc s t ⊆ uIcc 0 1 by
    rw [uIcc_of_le zero_le_one,uIcc_of_le k.le];exact Icc_subset_Icc i.1 j.2)
  by_contra! e
  have l : (∫ x in s..t,deriv τ x)≤(∫ _ in s..t,(0:ℝ)) := by
    apply intervalIntegral.integral_mono_ae_restrict k.le n.intervalIntegrable_deriv intervalIntegrable_const
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_of_ae q,ae_restrict_mem measurableSet_Ioo] with u a b
    exact le_of_not_gt fun r => e u b (a (Ioo_subset_Ioo i.1 j.2 b) r)
  rw [n.integral_deriv_eq_sub] at l
  simp only [intervalIntegral.integral_zero] at l
  exact h.not_ge (sub_nonpos.mp l)

end Transport
end Phase

end

/-! ## Regular values arbitrarily near an interior physical time -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Transport
variable {Δ m₀ : ℝ} {τ m M H : ℝ → ℝ} {G : Set ℝ}
variable (z₁ : Scale T τ)
include z₁

theorem Scale.around (q : Moving τ G) (i : s∈Icc 0 1) (j : τ s∈Ioo 0 T)
    (e : 0<h) :
    ∃ x∈G,∃ y∈G, x∈Icc 0 1 ∧ y∈Icc 0 1 ∧ x<s ∧ s<y ∧
      τ x∈Ioo 0 T ∧ τ y∈Ioo 0 T ∧ dist (τ x) (τ s)<h ∧ dist (τ y) (τ s)<h := by
  obtain ⟨v,l,r⟩ := exists_between (max_lt j.1 (sub_lt_self (τ s) e))
  obtain ⟨u,m,n⟩ := exists_between (lt_min j.2 (lt_add_of_pos_right (τ s) e))
  obtain ⟨l₁,l₂⟩ := max_lt_iff.mp l
  obtain ⟨n₁,n₂⟩ := lt_min_iff.mp n
  obtain ⟨a,g,ga⟩ := z₁.onto ⟨l₁.le,(r.trans j.2).le⟩
  obtain ⟨b,k,kb⟩ := z₁.onto ⟨(j.1.trans m).le,n₁.le⟩
  obtain ⟨x,o,p⟩ := z₁.some q g i (ga.trans_lt r)
  obtain ⟨y,o',p'⟩ := z₁.some q i k (m.trans_eq kb.symm)
  have xi : x∈Icc 0 1 := ⟨g.1.trans o.1.le,o.2.le.trans i.2⟩
  have yi : y∈Icc 0 1 := ⟨i.1.trans o'.1.le,o'.2.le.trans k.2⟩
  have xv := ga.symm.trans_le (z₁.ordered g xi o.1.le)
  have yu := (z₁.ordered yi k o'.2.le).trans_eq kb
  have xs := z₁.ordered xi i o.2.le
  have sy := z₁.ordered i yi o'.1.le
  refine ⟨x,p,y,p',xi,yi,o.2,o'.1,⟨l₁.trans_le xv,xs.trans_lt j.2⟩,
    ⟨j.1.trans_le sy,yu.trans_lt n₁⟩,?_,?_⟩
  · rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr xs)]
    linarith only [xv,l₂]
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr sy)]
  linarith only [yu,n₂]

end Transport
end Phase

end

/-! ## Recovery of the inverse from the moving part of the clock -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Transport
variable {Δ m₀ : ℝ} {τ m M H : ℝ → ℝ} {G : Set ℝ}
variable (z₁ : Scale T τ)
include z₁

theorem Scale.extend (q : Moving τ G) (h : ContinuousOn H (Ioo 0 T))
    (e : ∀ x∈G,τ x∈Ioo 0 T → H (τ x)=x)
    (i : s∈Icc 0 1) (j : τ s∈Ioo 0 T) : H (τ s)=s := by
  by_contra l
  obtain ⟨d,k,r⟩ := Metric.continuousWithinAt_iff.mp (h _ j) _ (dist_pos.mpr l)
  obtain ⟨x,xg,y,yg,_,_,a,b,u,v,dx,dy⟩ := z₁.around q i j k
  have xx := r u dx
  have yy := r v dy
  rw [e _ xg u,Real.dist_eq,Real.dist_eq] at xx
  rw [e _ yg v,Real.dist_eq,Real.dist_eq] at yy
  rcases lt_or_gt_of_ne l with m|m
  · rw [abs_of_neg (sub_neg.mpr m)] at yy
    linarith only [le_abs_self (y-H (τ s)),yy,b]
  rw [abs_of_pos (sub_pos.mpr m)] at xx
  linarith only [neg_le_abs (x-H (τ s)),xx,a]

omit z₁ in
def inverse (m₀ Δ : ℝ) (M : ℝ → ℝ) (x : ℝ) := (m₀+x-M x)/Δ

theorem Scale.inverse (d : 0<Δ) (u : ContinuousOn M (Ioo 0 T))
    (e : ∀ᵐ s,s∈Ioo 0 1 → 0<deriv τ s → τ s∈Ioo 0 T →
      M (τ s)=m₀+τ s-Δ*s) (i : s∈Icc 0 1) (j : τ s∈Ioo 0 T) :
    Transport.inverse m₀ Δ M (τ s)=s := by
  let G := {s | τ s∈Ioo 0 T → M (τ s)=m₀+τ s-Δ*s}
  have v : Moving τ G := e
  apply z₁.extend v _ _ i j
  · exact ((continuousOn_const.add continuousOn_id).sub u).div_const _
  intro x h k
  unfold Transport.inverse
  rw [h k]
  field_simp
  ring

theorem Scale.pin (q : Moving τ G) (v : AntitoneOn f (Icc 0 1))
    (u : ∀ s∈G,τ s∈Ioo 0 T → f s=P) (i : s∈Icc 0 1) (j : τ s∈Ioo 0 T) :
    f s=P := by
  obtain ⟨x,h,y,k,l,r,a,b,d,e,_⟩ := z₁.around q i j zero_lt_one
  exact le_antisymm ((v l i a.le).trans_eq (u x h d)) ((u y k e).symm.trans_le (v i r b.le))

end Transport
end Phase

end

/-! ## Affine conservation, strictness and the inverse on the open interval -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
variable {P b c d m M x y s t a h A T : ℝ} {u v f g : ℝ → ℝ}
namespace Transport
variable {Δ m₀ : ℝ} {τ m M H : ℝ → ℝ} {G : Set ℝ}

structure Link (T Δ : ℝ) (τ m M : ℝ → ℝ) : Prop where
  scale : Scale T τ
  pos : 0<Δ
  ac : AbsolutelyContinuousOnInterval m 0 1
  law : ∀ᵐ x,x∈Ioo 0 1 → HasDerivAt m (deriv τ x-Δ) x
  cont : ContinuousOn M (Ioo 0 T)
  agree : ∀ᵐ x,x∈Ioo 0 1 → 0<deriv τ x → τ x∈Ioo 0 T → M (τ x)=m x

variable (z₁ : Link T Δ τ m M)
include z₁
theorem Link.affine (i : s∈Icc 0 1) : m s=m 0+τ s-Δ*s := by
  have f : AbsolutelyContinuousOnInterval (fun x => x) 0 1 :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have v := z₁.ac.sub (z₁.scale.ac.sub (f.const_mul Δ))
  obtain ⟨C,c⟩ := v.const_of_ae_hasDerivAt_zero (by
    filter_upwards [z₁.law,z₁.scale.ac.ae_differentiableAt,
      Ioo_ae_eq_Icc (a:=(0:ℝ)) (b:=1)] with x q r t j
    have h := j
    rw [uIcc_of_le zero_le_one] at h
    exact ((q (Eq.mpr t h)).fun_sub ((r j).hasDerivAt.fun_sub
      ((hasDerivAt_id' x).const_mul Δ))).congr_deriv (by ring))
  have a := c 0 left_mem_uIcc
  have b := c s (by rwa [uIcc_of_le zero_le_one])
  simp only [Pi.sub_apply,z₁.scale.start] at a b
  linarith only [a,b]

theorem Link.left (i : s∈Icc 0 1) (j : τ s∈Ioo 0 T) :
    inverse (m 0) Δ M (τ s)=s := by
  apply z₁.scale.inverse z₁.pos z₁.cont _ i j
  filter_upwards [z₁.agree] with t a b c d
  exact (a b c d).trans (z₁.affine (Ioo_subset_Icc_self b))

theorem Link.all (i : s∈Icc 0 1) (j : τ s∈Ioo 0 T) : M (τ s)=m s := by
  have l := z₁.left i j
  rw [inverse,div_eq_iff z₁.pos.ne'] at l
  linarith only [l,z₁.affine i]

theorem Link.right (i : x∈Ioo 0 T) :
    inverse (m 0) Δ M x ∈Icc 0 1 ∧ τ (inverse (m 0) Δ M x)=x := by
  obtain ⟨s,h,rfl⟩ := z₁.scale.onto (Ioo_subset_Icc_self i)
  rw [z₁.left h i]
  exact ⟨h,rfl⟩

theorem Link.strict : StrictMonoOn τ {x | x∈Icc 0 1 ∧ τ x∈Ioo 0 T} := by
  intro s i t j l
  exact (z₁.scale.ordered i.1 j.1 l.le).lt_of_ne (fun h => l.ne
    ((z₁.left i.1 i.2).symm.trans ((congrArg (inverse (m 0) Δ M) h).trans (z₁.left j.1 j.2))))

theorem Link.increasing : StrictMonoOn (inverse (m 0) Δ M) (Ioo 0 T) := by
  intro s i t j l
  obtain ⟨a,u⟩ := z₁.right i
  obtain ⟨b,v⟩ := z₁.right j
  apply lt_of_not_ge
  intro h
  exact l.not_ge (v.symm.trans_le ((z₁.scale.ordered b a h).trans_eq u))

end Transport
end Phase

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Phase.Transport.Scale.some
#print axioms LengthGrowth.LongChords.Phase.Transport.Scale.onto
#print axioms LengthGrowth.LongChords.Phase.Transport.Scale.around
#print axioms LengthGrowth.LongChords.Phase.Transport.Scale.inverse
#print axioms LengthGrowth.LongChords.Phase.Transport.Scale.pin
#print axioms LengthGrowth.LongChords.Phase.Transport.Link.affine
#print axioms LengthGrowth.LongChords.Phase.Transport.Link.all
#print axioms LengthGrowth.LongChords.Phase.Transport.Link.strict
#print axioms LengthGrowth.LongChords.Phase.Transport.Link.increasing
