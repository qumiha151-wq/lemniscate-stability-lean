import PhaseHullFlow.AngularData
import Mathlib.Topology.MetricSpace.Contracting

/-! # Periodic resolvents for the angular equation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

def Filtered (P c : ℝ) (f v : ℝ → ℝ) :=
  AbsolutelyContinuousOnInterval v 0 P ∧ v P=v 0 ∧
    ∀ᵐ x,x∈uIoc 0 P → deriv v x=c*(f x-v x)

theorem ac_const (c a b : ℝ) : AbsolutelyContinuousOnInterval (fun _ => c) a b :=
  (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval

theorem ac_exp (c a b : ℝ) : AbsolutelyContinuousOnInterval (fun x => exp (c*x)) a b :=
  (show ContDiff ℝ 1 (fun x : ℝ => exp (c*x)) from
    (contDiff_const.mul contDiff_id).exp).contDiffOn.absolutelyContinuousOnInterval

theorem solve_first (i : 0<P) (j : c≠0) (h : IntervalIntegrable f volume 0 P) :
    ∃ v, Filtered P c f v := by
  let g := fun t => c*exp (c*t)*f t
  let G := fun x => ∫ t in 0..x,g t
  let b := G P/(exp (c*P)-1)
  let v := fun t => exp (-c*t)*(b+G t)
  have z : exp (c*P)-1≠0 := sub_ne_zero.mpr (mt (exp_eq_one_iff _).mp (mul_ne_zero j i.ne'))
  have k : IntervalIntegrable g volume 0 P :=
    h.continuousOn_mul (continuousOn_const.mul (ac_exp c _ _).continuousOn)
  have a : (0:ℝ)∈uIcc 0 P := left_mem_uIcc
  have m : AbsolutelyContinuousOnInterval G 0 P :=
    k.absolutelyContinuousOnInterval_intervalIntegral a
  refine ⟨v,(ac_exp (-c) _ _).fun_mul ((ac_const _ _ _).fun_add m),?_,?_⟩
  · have d : b+G P=exp (c*P)*b := by unfold b;field_simp;ring
    unfold v
    rw [d,neg_mul,exp_neg,←mul_assoc,inv_mul_cancel₀ (exp_pos _).ne',one_mul]
    simp [G]
  filter_upwards [k.ae_hasDerivAt_integral] with x t l
  have p : HasDerivAt G (g x) x := t (uIoc_subset_uIcc l) _ a
  have w := ((hasDerivAt_id' x).const_mul (-c)).exp.fun_mul (p.const_add b)
  unfold v
  rw [w.deriv]
  unfold g
  rw [neg_mul,exp_neg]
  have u := exp_pos (c*x)
  field_simp
  ring
end Angular

end

/-! ## Order estimate for both orientations of the periodic resolvent -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

theorem ac_decreasing (p : 0<P) (e : AbsolutelyContinuousOnInterval f 0 P)
    (q : ∀ᵐ x,x∈uIoc 0 P → deriv f x≤0) : AntitoneOn f (Icc 0 P) := by
  intro a i b j l
  have r := e.mono (show uIcc a b ⊆ uIcc 0 P by
    rw [uIcc_of_le p.le,uIcc_of_le l];exact Icc_subset_Icc i.1 j.2)
  have y := intervalIntegral.integral_mono_ae_restrict l (g:=fun _ => (0:ℝ))
    r.intervalIntegrable_deriv intervalIntegrable_const (by
      rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_of_ae q,ae_restrict_mem measurableSet_Ioo] with x h z
      exact h (by rw [uIoc_of_le p.le];exact ⟨i.1.trans_lt z.1,z.2.le.trans j.2⟩))
  rw [r.integral_deriv_eq_sub,intervalIntegral.integral_zero] at y
  exact sub_nonpos.mp y

theorem first_max (p : 0<P) (j : c≠0) (u : Filtered P c f F) (v : Filtered P c g Q)
    (h : ∀ x∈Icc (0:ℝ) P,f x-g x≤k) (i : x∈Icc 0 P) : F x-Q x≤k := by
  let Z := fun t => c*exp (c*t)*(F t-Q t-k)
  have e : AbsolutelyContinuousOnInterval Z 0 P :=
    ((ac_exp c _ _).const_mul c).fun_mul ((u.1.fun_sub v.1).fun_sub (ac_const k _ _))
  have m : AntitoneOn Z (Icc 0 P) := by
    apply ac_decreasing p e
    filter_upwards [u.1.ae_differentiableAt,v.1.ae_differentiableAt,u.2.2,v.2.2] with t a b l w y
    have o := uIoc_subset_uIcc y
    have r := ((((hasDerivAt_id' t).const_mul c).exp).const_mul c).fun_mul
      (((a o).hasDerivAt.fun_sub (b o).hasDerivAt).sub_const k)
    unfold Z
    rw [r.deriv,l y,w y]
    rw [uIcc_of_le p.le] at o
    linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg c) (exp_pos (c*t)).le)
      (sub_nonpos.mpr (h _ o))]
  have a := left_mem_Icc.mpr p.le
  have b := right_mem_Icc.mpr p.le
  have l : 0<c*(exp (c*P)-1) := by
    rcases j.lt_or_gt with w|w
    · exact mul_pos_of_neg_of_neg w (sub_neg.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos w p)))
    exact mul_pos w (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos w p)))
  have r := m a b p.le
  have s := m a i i.1
  have y := m i b i.2
  simp only [Z,mul_zero,exp_zero,mul_one,u.2.1,v.2.1] at r s y
  have t : F 0-Q 0-k≤0 := by apply nonpos_of_mul_nonpos_right _ l;linarith only [r]
  apply sub_nonpos.mp
  rcases j.lt_or_gt with w|w
  · exact nonpos_of_mul_nonneg_right ((mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg w.le (exp_pos _).le) t).trans y)
      (mul_neg_of_neg_of_pos w (exp_pos _))
  exact nonpos_of_mul_nonpos_right (s.trans (mul_nonpos_of_nonneg_of_nonpos w.le t))
    (mul_pos w (exp_pos _))
end Angular

end

/-! ## Sup norm for the product of two opposite filters -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

def Twice (P c : ℝ) (f v : ℝ → ℝ) :=
  ∃ w,Filtered P c f w ∧ Filtered P (-c) w v

theorem solve_twice (p : 0<P) (j : c≠0) (i : IntervalIntegrable f volume 0 P) :
    ∃ v,Twice P c f v := by
  obtain ⟨w,k⟩ := solve_first p j i
  obtain ⟨v,h⟩ := solve_first p (neg_ne_zero.mpr j) k.1.continuousOn.intervalIntegrable
  exact ⟨v,w,k,h⟩

theorem nonexpansive (p : 0<P) (j : c≠0) (u : Twice P c f F) (v : Twice P c g Q)
    (h : ∀ x∈Icc (0:ℝ) P,|f x-g x|≤k) (i : x∈Icc 0 P) : |F x-Q x|≤k := by
  obtain ⟨_,a,b⟩ := u
  obtain ⟨_,l,m⟩ := v
  have d := neg_ne_zero.mpr j
  rw [abs_sub_le_iff]
  refine ⟨first_max p d b m (fun _ t => first_max p j a l (fun x t => (abs_le.mp (h _ t)).2) t) i,?_⟩
  exact first_max p d m b (fun _ t => first_max p j l a
    (fun x t => (abs_sub_le_iff.mp (h _ t)).2) t) i
end Angular

end

/-! ## The flux equation by contraction on a compact interval -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

theorem flux_exists (p : 0<P) (j : c≠0) (i : IntervalIntegrable f volume 0 P)
    (e : ContinuousOn B (Icc 0 P)) (l : 0≤k) (r : k<1) (b : ∀ x∈Icc 0 P,|B x|≤k) :
    ∃ v, Twice P c (fun x => f x+B x*v x) v := by
  let W := C(Icc (0:ℝ) P,ℝ)
  let F (w : W) (x : ℝ) := f x+B x*w (projIcc 0 P p.le x)
  have h (w : W) : ∃ v,Twice P c (F w) v := by
    apply solve_twice p j
    apply i.add
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le p.le]
    exact e.mul (w.continuous.comp continuous_projIcc).continuousOn
  choose v q using h
  have u (w : W) : ContinuousOn (v w) (Icc 0 P) := by
    obtain ⟨_,_,z⟩ := q w
    simpa only [uIcc_of_le p.le] using z.1.continuousOn
  let L : W → W := fun w => ⟨_,(u w).domRestrict⟩
  have d : ContractingWith k.toNNReal L := by
    refine ⟨Real.toNNReal_lt_one.mpr r,LipschitzWith.of_dist_le_mul ?_⟩
    intro t s
    rw [Real.coe_toNNReal _ l]
    apply (ContinuousMap.dist_le (mul_nonneg l dist_nonneg)).mpr
    rintro ⟨x,y⟩
    rw [Real.dist_eq]
    refine nonexpansive p j (q t) (q s) ?_ y
    intro z m
    unfold F
    rw [add_sub_add_left_eq_sub,←mul_sub,abs_mul,←Real.dist_eq]
    exact mul_le_mul (b z m) (ContinuousMap.dist_apply_le_dist _) dist_nonneg l
  let w := ContractingWith.fixedPoint L d
  have a : L w=w := d.fixedPoint_isFixedPt
  have z (x) (y : x∈Icc (0:ℝ) P) : F w x=f x+B x*v w x := by
    have m : v w x=w ⟨x,y⟩ := DFunLike.congr_fun a ⟨x,y⟩
    unfold F
    rw [projIcc_of_mem p.le y,m]
  obtain ⟨Q,y,m⟩ := q w
  refine ⟨v w,Q,⟨y.1,y.2.1,?_⟩,m⟩
  filter_upwards [y.2.2] with x o t
  rw [o t,z x (by simpa only [uIcc_of_le p.le] using uIoc_subset_uIcc t)]
end Angular

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Angular.solve_first
#print axioms MigrationGeometry.PhaseHulls.Angular.first_max
#print axioms MigrationGeometry.PhaseHulls.Angular.solve_twice
#print axioms MigrationGeometry.PhaseHulls.Angular.nonexpansive
#print axioms MigrationGeometry.PhaseHulls.Angular.flux_exists
