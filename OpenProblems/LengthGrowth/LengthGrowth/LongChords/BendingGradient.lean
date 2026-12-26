import LengthGrowth.LongChords.PhaseComposition

/-! # Products and spatial derivatives at all times -/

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
namespace Pullback
open Time
variable {P a b C c d x y s t m n β : ℝ} {G : Set ℝ}
variable {N D M U f g p q : ℝ → ℝ}
variable {A J V W X Y : ℝ → ℝ → ℝ}

theorem sqdist (p : 0<P) (e : Continuous f) (j : Continuous g) :
    dist (embed P f) (embed P g)^2=(∫ s in 0..P,(f s-g s)^2) :=
  metric_gap p (.of_cont e.continuousOn) (.of_cont j.continuousOn)

theorem Strong.action (u : Strong P a b G V) (v : Spatial P G V)
    (m : ContinuousOn M (Icc a b)) :
    Strong P a b G (fun t x => M t*V t x) := by
  obtain ⟨L,r,e⟩ := u
  refine ⟨fun t => M t • L t,m.smul r,?_⟩
  intro s i
  simp only [e i]
  apply Lp.ext
  have k := v.cont s i
  have n : Continuous (fun x => M s*V s x) := continuous_const.mul k
  filter_upwards [Lp.coeFn_smul (M s) (embed P (V s)),
    coe_embed (Sq.of_cont k.continuousOn),coe_embed (Sq.of_cont n.continuousOn)] with x h g l
  simp only [h,l,Pi.smul_apply,g,smul_eq_mul]

theorem lift_two (p : 0<P) (u : Spatial P G V) (v : Spatial P G W) (r : Spatial P G X)
    (k : ∀ s∈G,∀ t∈G,∀ x,
      (X s x-X t x)^2≤C*((V s x-V t x)^2+(W s x-W t x)^2)) (i : s∈G) (j : t∈G) :
    dist (embed P (X s)) (embed P (X t))^2≤C*(dist (embed P (V s)) (embed P (V t))^2+
      dist (embed P (W s)) (embed P (W t))^2) := by
  have e {U : ℝ → ℝ → ℝ} (q : Spatial P G U) :
      Continuous (fun x => (U s x-U t x)^2) := ((q.cont _ i).sub (q.cont _ j)).pow 2
  rw [sqdist p (u.cont _ i) (u.cont _ j),sqdist p (v.cont _ i) (v.cont _ j),
    sqdist p (r.cont _ i) (r.cont _ j),←intervalIntegral.integral_add
      ((e u).intervalIntegrable _ _) ((e v).intervalIntegrable _ _),
    ←intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on p.le ((e r).intervalIntegrable _ _)
    ((continuous_const.mul ((e u).add (e v))).intervalIntegrable _ _) (fun _ _ => k _ i _ j _)

theorem Strong.combine (w : Clock a b G D N) (p : 0<P) (c : 0<C)
    (u : Spatial P G V) (v : Spatial P G W) (r : Spatial P G X)
    (l : Strong P a b G V) (m : Strong P a b G W)
    (k : ∀ s∈G,∀ t∈G,∀ x,
      (X s x-X t x)^2≤C*((V s x-V t x)^2+(W s x-W t x)^2)) :
    Strong P a b G X := by
  obtain ⟨L,y,e⟩ := l
  obtain ⟨R,z,d⟩ := m
  apply extension w
  intro s i ε h
  let δ := ε/(4*√C)
  have δ₁ : 0<δ := by unfold δ; positivity
  have g := w.good.trans Ioo_subset_Icc_self
  have n := (Metric.tendsto_nhds.mp ((y _ i).mono g) _ δ₁).and
    (Metric.tendsto_nhds.mp ((z _ i).mono g) _ δ₁)
  have := w.fills i
  obtain ⟨q,j,a₁,b₁⟩ := (eventually_mem_nhdsWithin.and n).exists
  obtain ⟨B,f,r₁⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp n
  refine ⟨B,f,embed P (X q),?_⟩
  intro t x t₁
  obtain ⟨l₁,l₂⟩ := r₁ (show t∈B ∩ G from ⟨x,t₁⟩)
  have a : dist (L t) (L q)<2*δ := by linarith only [dist_triangle_right (L t) (L q) (L s),a₁,l₁]
  have b : dist (R t) (R q)<2*δ := by linarith only [dist_triangle_right (R t) (R q) (R s),b₁,l₂]
  rw [e t₁,e j] at a
  rw [d t₁,d j] at b
  have o := (lift_two p u v r k t₁ j).trans (mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ dist_nonneg a.le 2) (pow_le_pow_left₀ dist_nonneg b.le 2)) c.le)
  have n₁ : C*((2*δ)^2+(2*δ)^2)=ε^2/2 := by
    unfold δ
    rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt c.le]
    field_simp
    ring
  rw [n₁] at o
  nlinarith only [o,h,dist_nonneg (x:=embed P (X t)) (y:=embed P (X q))]

end Pullback
end Phase

end

/-! ## Recognition of the derivative from a dense set of spatial tests -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
namespace Pullback
open Time
variable {P a b C c d x y s t m n β : ℝ} {G : Set ℝ}
variable {N D M U f g p q : ℝ → ℝ}
variable {A J V W X Y : ℝ → ℝ → ℝ}

def gradient (X : ℝ → ℝ → ℝ) t := deriv (X t)

structure Derivative (a b : ℝ) (X : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun t => embed 1 (gradient X t)) (Icc a b)
  sq : ∀ t∈Icc a b,Sq 1 (gradient X t)
  integral : ∀ t∈Icc a b,∀ x∈Icc 0 1,(∫ s in 0..x,gradient X t s)=X t x-X t 0

theorem derivative_sq (p : 0<P) (L : Space P) (i : ⇑L =ᵐ[volume.restrict (Ioc 0 P)] f) :
    Sq P f ∧ L=embed P f := by
  have j := (Lp.memLp L).ae_eq i
  have k : Sq P f := by
    rw [Sq,intervalIntegrable_iff_integrableOn_Ioc_of_le p.le,
      intervalIntegrable_iff_integrableOn_Ioc_of_le p.le]
    exact ⟨j.integrable (by norm_num),(memLp_two_iff_integrable_sq j.1).mp j⟩
  exact ⟨k,Lp.ext (i.trans (coe_embed k).symm)⟩

theorem recognized (w : Clock a b G D N) (h : Strong 1 a b G V) (p : Spatial 1 G V)
    (m : ∀ x∈Icc 0 1,ContinuousOn (fun t => X t x) (Icc a b))
    (y : ∀ s∈G,∀ x,HasDerivAt (X s) (V s x) x) :
    Derivative a b X := by
  obtain ⟨L,r,e⟩ := h
  have k (t) (i : t∈Icc a b) (x) (j : x∈Icc 0 1) :
      (∫ s in 0..x,L t s)=X t x-X t 0 := by
    have f := (integral_cont j).comp_continuousOn r
    have q := isClosed_Icc.isClosed_eq f ((m x j).sub (m 0 (left_mem_Icc.mpr zero_le_one)))
    apply (closure_minimal _ q (w.dense i)).2
    intro s l
    refine ⟨Ioo_subset_Icc_self (w.good l),?_⟩
    simp only [Function.comp_apply,e l]
    rw [Recovery.Evolution.IntervalTests.integral_embed (.of_cont (p.cont s l).continuousOn) j]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => y s l u)
      ((p.cont s l).intervalIntegrable _ _)
  have v (t) (i : t∈Icc a b) := derivative_sq zero_lt_one (L t) (identify zero_lt_one (L t) (k t i))
  refine ⟨r.congr (fun _ i => (v _ i).2.symm),fun _ i => (v _ i).1,?_⟩
  intro t i x j
  have n := k t i x j
  rw [(v _ i).2,Recovery.Evolution.IntervalTests.integral_embed (v _ i).1 j] at n
  exact n

end Pullback
end Phase

end

/-! ## Bounded product and norm of the two components -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
namespace Pullback
open Time
variable {P a b C c d x y s t m n β : ℝ} {G : Set ℝ}
variable {N D M U f g p q : ℝ → ℝ}
variable {A J V W X Y : ℝ → ℝ → ℝ}

def normAt (V W : ℝ → ℝ → ℝ) (t x : ℝ) := radius (V t x) (W t x)

theorem Spatial.rad (v : Spatial P G V) (w : Spatial P G W) :
    Spatial P G (normAt V W) := by
  refine ⟨fun s i => ?_,fun s i x => ?_⟩
  · exact (((v.cont s i).pow 2).add ((w.cont s i).pow 2)).sqrt
  · unfold normAt
    rw [v.loop _ i x,w.loop _ i x]

theorem Spatial.mul (v : Spatial P G V) (w : Spatial P G W) :
    Spatial P G (fun t x => V t x*W t x) :=
  ⟨fun s i => (v.cont _ i).mul (w.cont _ i),fun s i x => by rw [v.loop _ i x,w.loop _ i x]⟩

theorem Strong.rad (l : Clock a b G D N) (p : 0<P)
    (v : Spatial P G V) (w : Spatial P G W) (i : Strong P a b G V)
    (j : Strong P a b G W) : Strong P a b G (normAt V W) := by
  apply Strong.combine l p zero_lt_one v w (v.rad w) i j
  intro s _ t _ x
  rw [one_mul]
  exact Recovery.Planar.radial _ _ _ _

theorem product_diff (i : |y|≤d) (j : |m|≤d) :
    (x*y-m*n)^2 ≤ 2*d^2*((x-m)^2+(y-n)^2) := by
  have u := pow_le_pow_left₀ (abs_nonneg _) i 2
  have v := pow_le_pow_left₀ (abs_nonneg _) j 2
  rw [sq_abs] at u v
  linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg (x-m)),
    mul_le_mul_of_nonneg_right v (sq_nonneg (y-n)),sq_nonneg ((x-m)*y-m*(y-n))]

theorem Strong.mul (l : Clock a b G D N) (p : 0<P) (z : 0<d)
    (v : Spatial P G V) (w : Spatial P G W) (i : Strong P a b G V)
    (j : Strong P a b G W) (u : ∀ t∈G,∀ x,|V t x|≤d) (k : ∀ t∈G,∀ x,|W t x|≤d) :
    Strong P a b G (fun t x => V t x*W t x) := by
  apply Strong.combine l p (show 0<2*d^2 by positivity) v w (v.mul w) i j
  exact fun _ h _ r _ => product_diff (k _ h _) (u _ r _)

end Pullback
end Phase

end

/-! ## Chain rule for the phase parametrization -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Phase
namespace Pullback
open Time
variable {P a b C c d x y s t m n β : ℝ} {G : Set ℝ}
variable {N D M U f g p q : ℝ → ℝ}
variable {A J V W X Y : ℝ → ℝ → ℝ}
variable {T R L : ℝ → ℝ → ℝ} {Z : ℝ → Slice P}

def pull (A X : ℝ → ℝ → ℝ) (s : ℝ) := X s ∘ A s

def regular (a b : ℝ) (X : ℝ → ℝ → ℝ) :=
  ∀ x∈Icc 0 1,ContinuousOn (fun t => X t x) (Icc a b)

structure Change (P c d a b : ℝ) (G : Set ℝ) (A J V W : ℝ → ℝ → ℝ)
    (M : ℝ → ℝ) : Prop where
  chart : Chart P c a b G A J
  period : 0<P
  positive : 0<d
  left : Spatial P G V
  right : Spatial P G W
  size : ∀ t∈G,∀ x,normAt V W t x≤d
  jac : ∀ t∈G,∀ x,J t x=M t*normAt V W t (A t x)

theorem Strong.of_trace (p : 0<P) (w : Clock a b G D N) (l : DerivativeTrace P a b G X V) :
    Strong P a b G (gradient X) := by
  obtain ⟨L,r,e,_⟩ := l
  refine ⟨L,r,?_⟩
  intro t i
  exact (derivative_sq p (L t) (e t (Ioo_subset_Icc_self (w.good i)))).2

theorem Chain (r : Chart P c a b G A J)
    (h : ∀ t∈G,Differentiable ℝ (X t)) (i : s∈G) (x : ℝ) :
    HasDerivAt (pull A X s) (gradient X s (A s x)*J s x) x :=
  (h _ i _).hasDerivAt.comp x ((r.change _ i).eqn x)

theorem Chart.spatial (r : Chart P c a b G A J) (u : Spatial P G V) :
    Spatial 1 G (pull A V) := by
  refine ⟨fun s i => (u.cont _ i).comp (r.change _ i).continuous,fun s i x => ?_⟩
  simp only [pull,Function.comp_apply,(r.change _ i).shift,u.loop _ i _]

theorem Spatial.scalar (u : Spatial P G V) (M : ℝ → ℝ) :
    Spatial P G (fun t x => M t*V t x) :=
  ⟨fun s i => continuous_const.mul (u.cont _ i),fun s i x => by rw [u.loop _ i x]⟩

end Pullback
end Phase

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Phase.Pullback.Strong.combine
#print axioms LengthGrowth.LongChords.Phase.Pullback.Strong.action
#print axioms LengthGrowth.LongChords.Phase.Pullback.recognized
#print axioms LengthGrowth.LongChords.Phase.Pullback.Strong.rad
#print axioms LengthGrowth.LongChords.Phase.Pullback.Strong.mul
#print axioms LengthGrowth.LongChords.Phase.Pullback.Chain
#print axioms LengthGrowth.LongChords.Phase.Pullback.Chart.spatial
