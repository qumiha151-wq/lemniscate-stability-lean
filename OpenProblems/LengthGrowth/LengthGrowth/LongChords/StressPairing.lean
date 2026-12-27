import LengthGrowth.LongChords.SimultaneousTests

/-! # Smooth test pairings in the spatial Hilbert space -/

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
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Dissipation
open Label Label.Geometry Average
variable {B : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

namespace Gradient
open Frenet Phase.Time Evolution.IntervalTests
variable {W₁ W₂ : ℝ → ℝ} {B : ℝ}

theorem ct_sq (i : Continuous f) : Phase.Sq 1 f := Phase.Sq.of_cont i.continuousOn
theorem add (i : Continuous f) (j : Continuous g) :
    embed 1 (fun x => f x+g x)=embed 1 f+embed 1 g := by
  apply Lp.ext
  filter_upwards [coe_embed (ct_sq (i.add j)),coe_embed (ct_sq i),coe_embed (ct_sq j),
    Lp.coeFn_add (embed 1 f) (embed 1 g)] with t k p q v
  exact k.trans ((congrArg₂ (·+·) p q).symm.trans v.symm)
theorem smul (i : Continuous f) (a : ℝ) :
    embed 1 (fun x => a*f x)=a • embed 1 f := by
  apply Lp.ext
  filter_upwards [coe_embed (ct_sq ((continuous_const (y:=a)).mul i)),coe_embed (ct_sq i),
    Lp.coeFn_smul a (embed 1 f)] with t k p v
  exact k.trans ((congrArg (a*·) p).symm.trans v.symm)
theorem sub (i : Continuous f) (j : Continuous g) :
    embed 1 (fun x => f x-g x)=embed 1 f-embed 1 g := by
  apply Lp.ext
  filter_upwards [coe_embed (ct_sq (i.sub j)),coe_embed (ct_sq i),coe_embed (ct_sq j),
    Lp.coeFn_sub (embed 1 f) (embed 1 g)] with t k p q v
  exact k.trans ((congrArg₂ (·-·) p q).symm.trans v.symm)

def smooth : Submodule ℝ L where
  carrier := {y | ∃ f : ℝ → ℝ,ContDiff ℝ 1 f ∧ embed 1 f=y}
  zero_mem' := by
    refine ⟨fun _ => 0,contDiff_const,?_⟩
    apply Lp.ext
    exact (coe_embed (ct_sq continuous_const)).trans (Lp.coeFn_zero _ _ _).symm
  add_mem' := by
    rintro _ _ ⟨f,a,rfl⟩ ⟨g,b,rfl⟩
    exact ⟨_,a.add b,add a.continuous b.continuous⟩
  smul_mem' := by
    rintro a _ ⟨f,b,rfl⟩
    exact ⟨_,contDiff_const.mul b,smul b.continuous a⟩

def toTest (y : smooth) : ℝ → ℝ := Classical.choose y.property
theorem test_ct (y : smooth) : ContDiff ℝ 1 (toTest y) := (Classical.choose_spec y.property).1
theorem test_exact (y : smooth) : embed 1 (toTest y)=y := (Classical.choose_spec y.property).2
end Gradient
end Dissipation
end Material
end Recovery

end

/-! ## The boundary pairing as a bounded functional -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Dissipation
open Label Label.Geometry Average
variable {B : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

namespace Gradient
open Frenet Phase.Time Evolution.IntervalTests
variable {W₁ W₂ : ℝ → ℝ} {B : ℝ}

theorem cd (h : ContDiff ℝ 1 f) : Differentiable ℝ f := h.differentiable (by decide)
theorem f_add (a : Continuous W₁) (i : ContDiff ℝ 1 f) (j : ContDiff ℝ 1 g) :
    Frenet.functional W₁ (fun x => f x+g x)=Frenet.functional W₁ f+Frenet.functional W₁ g := by
  have h : deriv (fun x => f x+g x)=fun x => deriv f x+deriv g x :=
    funext fun x => (((cd i x).hasDerivAt).add (cd j x).hasDerivAt).deriv
  unfold Frenet.functional Average.pair
  rw [h]
  simp only [add_mul]
  rw [intervalIntegral.integral_add (f:=fun x => deriv f x*W₁ x) (g:=fun x => deriv g x*W₁ x)
    (((i.continuous_deriv le_rfl).mul a).intervalIntegrable _ _)
    (((j.continuous_deriv le_rfl).mul a).intervalIntegrable _ _)]
  ring

theorem f_smul (i : ContDiff ℝ 1 f) (c) :
    Frenet.functional W₁ (fun x => c*f x)=c*Frenet.functional W₁ f := by
  have h : deriv (fun x => c*f x)=fun x => c*deriv f x :=
    funext fun x => (((cd i x).hasDerivAt).const_mul c).deriv
  unfold Frenet.functional Average.pair
  rw [h]
  simp only [mul_assoc,intervalIntegral.integral_const_mul]
  ring

def Estimate (W₁ : ℝ → ℝ) (B : ℝ) :=
  ∀ f : ℝ → ℝ,ContDiff ℝ 1 f → |Frenet.functional W₁ f|≤B*‖embed 1 f‖

theorem Estimate.respects (h : Estimate W₁ B) (a : Continuous W₁)
    (i : ContDiff ℝ 1 f) (j : ContDiff ℝ 1 g) (k : embed 1 f=embed 1 g) :
    Frenet.functional W₁ f=Frenet.functional W₁ g := by
  have t := h _ (i.add (contDiff_const (c:=(-1:ℝ)) |>.mul j))
  rw [f_add a i (contDiff_const.mul j),f_smul j,
    add (g:=fun x => -1*g x) i.continuous (continuous_const.mul j.continuous),smul j.continuous,k,
    neg_one_smul,add_neg_cancel,norm_zero,mul_zero,neg_one_mul,←sub_eq_add_neg] at t
  exact sub_eq_zero.mp (abs_nonpos_iff.mp t)
end Gradient
end Dissipation
end Material
end Recovery

end

/-! ## Identifying a continuous function by integration by parts -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Dissipation
open Label Label.Geometry Average
variable {B : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

namespace Gradient
open Frenet Phase.Time Evolution.IntervalTests
variable {W₁ W₂ : ℝ → ℝ} {B : ℝ}

theorem primitive_ct (a : Continuous f) : ContDiff ℝ 1 (prim f) := by
  have h := prime a
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (h x).differentiableAt,?_⟩
  rwa [show deriv (prim f)=f from funext fun x => (h x).deriv]

theorem rigid (a : ContinuousOn W₁ (Icc 0 1))
    (j : ∀ f,ContDiff ℝ 1 f → Frenet.functional W₁ f=0) (i : x∈Icc 0 1) :
    W₁ x=W₁ 1 := by
  let V (x) := W₁ (trim x)-W₁ 1
  have l : Continuous V := (a.comp_continuous trim_ct trim_mem).sub continuous_const
  have h := j (prim V) (primitive_ct l)
  rw [Frenet.functional,show deriv (prim V)=V from funext fun x => (prime l x).deriv,
    show prim V 0=0 by simp [prim],zero_mul,sub_zero,prim,
    ←intervalIntegral.integral_mul_const,Average.pair] at h
  have r : (∫ y in (0:ℝ)..1,V y^2)=0 := by
    have m : IntervalIntegrable (fun y => V y*W₁ y) volume 0 1 :=
      (l.continuousOn.mul a).intervalIntegrable_of_Icc zero_le_one
    have k : IntervalIntegrable (fun y => V y*W₁ 1) volume 0 1 :=
      (l.mul continuous_const).intervalIntegrable _ _
    rw [←intervalIntegral.integral_sub k m] at h
    have s : (∫ y in (0:ℝ)..1,V y^2) =
        -(∫ y in (0:ℝ)..1,V y*W₁ 1 - V y*W₁ y) := by
      rw [←intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro y u
      rw [uIcc_of_le zero_le_one] at u
      simp only [V,trim_eq u]
      ring
    rw [s,h,neg_zero]
  by_contra d
  have o : V x≠0 := by rw [show V x=W₁ x-W₁ 1 by simp [V,trim_eq i]]; exact sub_ne_zero.mpr d
  exact (intervalIntegral.integral_pos zero_lt_one (l.pow 2).continuousOn
    (fun _ _ => sq_nonneg _) ⟨x,i,sq_pos_of_ne_zero o⟩).ne' r
end Gradient
end Dissipation
end Material
end Recovery

end

/-! ## Interval primitives of the Hilbert representative -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Dissipation
open Label Label.Geometry Average
variable {B : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

namespace Gradient
open Frenet Phase.Time Evolution.IntervalTests
variable {W₁ W₂ : ℝ → ℝ} {B : ℝ}

theorem iq (v : L) : IntervalIntegrable (fun t => v t) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    ((Lp.memLp v).integrable (by norm_num))
theorem prim_ac (v : L) : AbsolutelyContinuousOnInterval (prim (fun t => v t)) 0 1 :=
  (iq v).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
theorem f_prim (v : L) (a : ContDiff ℝ 1 f) :
    Frenet.functional (prim (fun t => v t)) f=inner ℝ (embed 1 f) v := by
  have b := a.contDiffOn.absolutelyContinuousOnInterval (a:=(0:ℝ)) (b:=1)
  have c := prim_ac v
  have h := b.integral_mul_deriv_eq_deriv_mul c
  have y := Phase.Time.identify (f:=prim (fun t => v t)) zero_lt_one v (by
    intro x _
    simp only [prim,intervalIntegral.integral_same,sub_zero])
  rw [Frenet.functional,Average.pair,←h,intervalIntegral.integral_of_le zero_le_one,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [y,coe_embed (ct_sq a.continuous)] with x i j
  rw [j,Real.inner_apply,i,mul_comm]

theorem integral_rep (v : L) (a : Continuous W₁) (p : ∀ f,ContDiff ℝ 1 f →
    Frenet.functional W₁ f=inner ℝ (embed 1 f) v) :
    ∀ x∈Icc (0:ℝ) 1,(∫ t in (0:ℝ)..x,v t)=W₁ x-W₁ 0 := by
  let H := prim (fun t => v t)
  have c : ContinuousOn H (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using (prim_ac v).continuousOn
  have b (f) (j : ContDiff ℝ 1 f) : Frenet.functional (fun x => W₁ x-H x) f=0 := by
    have l : IntervalIntegrable (fun x => deriv f x*W₁ x) volume 0 1 :=
      ((j.continuous_deriv le_rfl).mul a).intervalIntegrable _ _
    have k : IntervalIntegrable (fun x => deriv f x*H x) volume 0 1 :=
      ((j.continuous_deriv le_rfl).continuousOn.mul c).intervalIntegrable_of_Icc zero_le_one
    have e : Frenet.functional W₁ f=Frenet.functional H f := (p f j).trans (f_prim v j).symm
    unfold Frenet.functional Average.pair at *
    simp only [mul_sub,intervalIntegral.integral_sub l k]
    linarith only [e]
  have y {x} (i : x∈Icc 0 1) : W₁ x-H x=W₁ 1-H 1 := rigid (a.continuousOn.sub c) b i
  intro x i
  have u : H 0=0 := by simp [H,prim]
  change H x=_
  linarith only [y i,y (left_mem_Icc.mpr zero_le_one),u]
end Gradient
end Dissipation
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.ct_sq
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.add
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.smul
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.sub
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.test_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.test_exact
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.cd
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.f_add
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.f_smul
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.Estimate.respects
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.primitive_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.rigid
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.iq
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.prim_ac
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.f_prim
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Gradient.integral_rep
