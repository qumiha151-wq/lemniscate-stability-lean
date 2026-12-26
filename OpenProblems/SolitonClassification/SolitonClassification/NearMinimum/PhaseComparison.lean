import SolitonClassification.NearMinimum.MarkedAlternative

/-! # A positive comparison principle with integrable phase errors -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
namespace PhaseOrder
variable {x y k a b c t r C D H ε T : ℝ} {M N P Z h : ℝ → ℝ}

/-- A simultaneous first-contact principle. The term 3/t can be removed
exactly by multiplication by t³. -/
theorem cone (p : 0<a) (m : 0<M a) (n : 0<N a)
    (d : ∀ t∈Icc a b, ∃ x y, HasDerivAt M x t ∧ HasDerivAt N y t ∧
      (0≤M t → 0≤N t → 0≤t*x+3*M t ∧ 0≤y))
    (i : t∈Icc a b) : 0<M t ∧ 0<N t := by
  have c : ContinuousOn (fun s => max (-M s) (-N s)) (Icc a b) := by
    intro x j
    obtain ⟨_,_,g,h,_⟩ := d _ j
    exact (g.continuousAt.neg.max h.continuousAt.neg).mono_left nhdsWithin_le_nhds
  have u : max (-M a) (-N a)<0 := max_lt (neg_neg_of_pos m) (neg_neg_of_pos n)
  have r := Ray.fence c u
  suffices max (-M t) (-N t)<0 by
    exact ⟨neg_neg_iff_pos.mp (max_lt_iff.mp this).1,neg_neg_iff_pos.mp (max_lt_iff.mp this).2⟩
  refine r ?_ t i
  intro s j e
  have g {x} (v : x∈Icc a s) : 0≤M x ∧ 0≤N x :=
    ⟨neg_nonpos.mp (max_le_iff.mp (e _ v)).1,neg_nonpos.mp (max_le_iff.mp (e _ v)).2⟩
  have l := Ray.rises (f:=fun x => x^3*M x) j.1 (by
    intro x v
    obtain ⟨z,_,k,_,h⟩ := d x ⟨v.1,v.2.trans j.2⟩
    refine ⟨_,((hasDerivAt_id' x).pow 3).mul k,?_⟩
    have b := (h (g v).1 (g v).2).1
    norm_num
    linarith only [mul_nonneg (sq_nonneg x) b])
  have k := Ray.rises (f:=N) j.1 (by
    intro x v
    obtain ⟨_,_,_,h,w⟩ := d x ⟨v.1,v.2.trans j.2⟩
    exact ⟨_,h,(w (g v).1 (g v).2).2⟩)
  have v := p.trans_le j.1
  have z := pos_of_mul_pos_right ((mul_pos (pow_pos p 3) m).trans_le l) (pow_pos v 3).le
  exact max_lt (neg_neg_of_pos z) (neg_neg_of_pos (n.trans_le k))

/-- Comparison at the cube root of the phase. Errors are measured
per unit of that time variable. -/
structure Law (k a b C D : ℝ) (P M N : ℝ → ℝ) : Prop where
  start : 0<a
  scale : 0≤k
  constant : 0<C
  evolution : ∀ t∈Icc a b, ∃ x y u v,
    HasDerivAt M x t ∧ HasDerivAt N y t ∧
    0≤u ∧ u≤6 ∧ 0≤v ∧ v≤C*k ∧ 0≤P t ∧ P t≤C*k ∧
    |t*x+3*M t-u*N t|≤C/t ∧ |y-v*M t-P t*D|≤C/t^2

theorem Law.neg (p : Law k a b C D P M N) : Law k a b C (-D) P (-M) (-N) := by
  refine ⟨p.start,p.scale,p.constant,?_⟩
  intro t i
  obtain ⟨x,y,u,v,d,e,r,s,m,n,l,h,A,B⟩ := p.evolution t i
  refine ⟨_,_,u,v,d.neg,e.neg,r,s,m,n,l,h,?_,?_⟩
  · rw [show t*(-x)+3*(-M) t-u*(-N) t= -(t*x+3*M t-u*N t) by simp;ring,abs_neg]
    exact A
  rw [show -y-v*(-M) t-P t*(-D)= -(y-v*M t-P t*D) by simp;ring,abs_neg]
  exact B

theorem Law.restrict (p : Law k a b C D P M N) (l : a≤T) (r : t≤b) :
    Law k T t C D P M N :=
  ⟨p.start.trans_le l,p.scale,p.constant,fun _ i =>
    p.evolution _ ⟨l.trans i.1,i.2.trans r⟩⟩

end PhaseOrder

end

/-! ## An explicit supersolution for both signs of the comparison error -/

section
namespace PhaseOrder
variable {x y k a b c t r C D H ε T : ℝ} {M N P Z h : ℝ → ℝ}

def barrier (C k a ε t : ℝ) := (ε+C/a-C/t)*exp (3*C*k*t)
def budget (C H a ε : ℝ) := (ε+C/a)*exp (3*C*H)

theorem bounds (l : 0<a) (m : 0<C) (j : 0≤k) (p : 0<ε) (i : a≤t) (u : k*t≤H) :
    ε≤barrier C k a ε t ∧ barrier C k a ε t≤budget C H a ε := by
  have r := l.trans_le i
  have w : ε≤ε+C/a-C/t := by linarith only [div_le_div_of_nonneg_left m.le l i]
  refine ⟨w.trans (le_mul_of_one_le_right (p.le.trans w) (Real.one_le_exp (by positivity))),?_⟩
  exact mul_le_mul (sub_le_self _ (by positivity : 0≤C/t))
    (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left u m.le]))
    (exp_pos _).le (by positivity)

theorem derivative (l : 0<a) (m : 0<C) (j : 0≤k) (p : 0<ε) (i : a≤t) :
    ∃ y, HasDerivAt (barrier C k a ε) y t ∧
      C/t^2+3*C*k*barrier C k a ε t≤y ∧ C/t≤t*y := by
  have r := l.trans_le i
  have w := (bounds l m j p i le_rfl).1
  have d : HasDerivAt (fun t => ε+C/a-C/t) (C/t^2) t := by
    apply (((hasDerivAt_const t C).div (hasDerivAt_id' t) r.ne').const_sub _).congr_deriv
    ring
  have y := d.mul (hasDerivAt_const_mul (3*C*k)).exp
  have h : C/t^2≤C/t^2*exp (3*C*k*t) :=
    le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))
  refine ⟨_,y,?_,?_⟩
  · unfold barrier;linarith only [h]
  have g : C/t=t*(C/t^2) := by field_simp
  have q := mul_nonneg (by positivity : 0≤t*(3*C*k)) (p.le.trans w)
  unfold barrier at q
  linarith only [q,g,mul_le_mul_of_nonneg_left h r.le]

theorem signs {u v x y F D P G s : ℝ} (h : 0≤F)
    (a : 0≤u) (b : u≤6) (c : 0≤v) (d : v≤C*k) (e : 0≤P) (g : P≤C*k) (l : -F≤D)
    (j : |t*x+3*r-u*s|≤C/t) (i : |y-v*r-P*D|≤C/t^2)
    (m : C/t^2+3*C*k*F≤G) (n : C/t≤t*G)
    (z : 0≤r+2*F) (w : 0≤s+F) : 0≤t*(x+2*G)+3*(r+2*F) ∧ 0≤y+G := by
  constructor
  · have k := (abs_nonneg _).trans j
    linarith only [(abs_le.mp j).1,n,k,mul_nonneg a w,mul_le_mul_of_nonneg_right b h]
  linarith only [(abs_le.mp i).1,m,mul_nonneg c z,mul_le_mul_of_nonneg_left l e,
    mul_le_mul_of_nonneg_right d h,mul_le_mul_of_nonneg_right g h]

end PhaseOrder

end

/-! ## Uniform one-sided stability on arbitrarily long cubic-phase windows -/

section
namespace PhaseOrder
variable {x y k a b c t r C D H ε T : ℝ} {M N P Z h : ℝ → ℝ}

namespace Law
variable (p : Law k a b C D P M N)
include p

theorem guarded (j : 0<ε) (z : -ε≤D) (m : -ε<M a) (n : -ε<N a)
    (e : k*b≤H) (i : t∈Icc a b) :
    -(2*barrier C k a ε t)≤M t ∧ -barrier C k a ε t≤N t := by
  let F := barrier C k a ε
  have g {x} (h : x∈Icc a b) : ε≤F x ∧ F x≤budget C H a ε :=
    bounds p.start p.constant p.scale j h.1 ((mul_le_mul_of_nonneg_left h.2 p.scale).trans e)
  have o := (g (left_mem_Icc.mpr (i.1.trans i.2))).1
  have h := cone (M:=fun x => M x+2*F x) (N:=fun x => N x+F x) p.start
    (by linarith only [m,o,j]) (by linarith only [n,o]) (b:=b) (by
      intro x k'
      obtain ⟨x',y',u,v,r,s,h₁,h₂,h₃,h₄,h₅,h₆,H₁,H₂⟩ := p.evolution _ k'
      obtain ⟨y,d,l,w⟩ := derivative p.start p.constant p.scale j k'.1
      have u := (g k').1
      exact ⟨_,_,r.add (d.const_mul 2),s.add d,
        signs (j.le.trans u) h₁ h₂ h₃ h₄ h₅ h₆ ((neg_le_neg u).trans z) H₁ H₂ l w⟩) i
  change -(2*F t)≤M t ∧ -F t≤N t
  constructor <;> linarith only [h]

theorem lower (j : 0<ε) (z : -ε≤D) (m : -ε<M a) (n : -ε<N a)
    (e : k*b≤H) (i : t∈Icc a b) :
    -(2*budget C H a ε)≤M t ∧ -budget C H a ε≤N t := by
  have h := p.guarded j z m n e i
  have l := (bounds p.start p.constant p.scale j i.1
    ((mul_le_mul_of_nonneg_left i.2 p.scale).trans e)).2
  constructor <;> linarith only [h,l]

theorem signal (j : 0<ε) (z : 0≤D) (m : -ε<M a) (n : -ε<N a)
    (e : k*b≤H) (i : a≤b) (kZ : ∀ t∈Icc a b, ∃ x, HasDerivAt Z x t ∧ x≤P t) :
    (Z b-Z a)*D-budget C H a ε≤N b := by
  let F := barrier C k a ε
  have l {t} (g : t∈Icc a b) := p.guarded j ((neg_nonpos.mpr j.le).trans z) m n e g
  have u := Ray.rises (f:=fun t => N t+F t-Z t*D) i (by
    intro t g
    obtain ⟨_,y,_,v,_,r,_,_,c,d,_,_,_,s⟩ := p.evolution _ g
    obtain ⟨x,h,o,_⟩ := derivative p.start p.constant p.scale j g.1
    obtain ⟨q,w,a⟩ := kZ t g
    have b := (bounds p.start p.constant p.scale j g.1 le_rfl).1
    have t₀ := mul_nonneg (c.trans d) (j.le.trans b)
    refine ⟨_,(r.add h).sub (w.mul_const _),?_⟩
    linarith only [o,(abs_le.mp s).1,t₀,mul_le_mul_of_nonneg_left (l g).1 c,
      mul_le_mul_of_nonneg_right d (j.le.trans b),mul_le_mul_of_nonneg_right a z])
  have r := (bounds p.start p.constant p.scale j i e).2
  dsimp only [F] at u
  linarith only [u,r,(l (left_mem_Icc.mpr i)).2]

end Law
end PhaseOrder

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.PhaseOrder.cone
#print axioms ClosedSimilarity.Limits.NearMinimum.PhaseOrder.Law.neg
#print axioms ClosedSimilarity.Limits.NearMinimum.PhaseOrder.derivative
#print axioms ClosedSimilarity.Limits.NearMinimum.PhaseOrder.signs
#print axioms ClosedSimilarity.Limits.NearMinimum.PhaseOrder.Law.lower
#print axioms ClosedSimilarity.Limits.NearMinimum.PhaseOrder.Law.signal
