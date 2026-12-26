import LengthGrowth.LongChords.StrongStress

/-! # Inversion and length recovery on an annulus -/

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
namespace Planar
open Phase Phase.Time
variable {w z r l₁ : ℝ → ℝ} {x₁ x₂ y₁ y₂ m n : ℝ}

def N (x y : ℝ) := x^2+y^2
def diff (x y u v : ℝ) := N (x-u) (y-v)

theorem pos (x y : ℝ) : 0≤N x y := by unfold N;positivity

theorem dot (x y u v : ℝ) : x*u+y*v≤radius x y*radius u v := by
  unfold radius
  rw [←Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  linarith only [sq_nonneg (x*v-y*u)]

theorem radial (x y u v : ℝ) : (radius x y-radius u v)^2≤diff x y u v := by
  have r (x y) : radius x y^2=x^2+y^2 := Real.sq_sqrt (by positivity)
  unfold diff N
  linarith only [r x y,r u v,dot x y u v]

def invX (x y : ℝ) := x/N x y
def invY (x y : ℝ) := y/N x y

theorem inv_metric (l : 0<N x₁ y₁) (k : 0<N x₂ y₂) :
    diff (invX x₁ y₁) (invY x₁ y₁) (invX x₂ y₂) (invY x₂ y₂)=
      diff x₁ y₁ x₂ y₂/(N x₁ y₁*N x₂ y₂) := by
  unfold diff invX invY N at *
  field_simp
  ring

theorem inv_radius (l : 0<N x₁ y₁) : N (invX x₁ y₁) (invY x₁ y₁)=1/N x₁ y₁ := by
  unfold invX invY N at *
  field_simp

theorem inv_bound (q : 0<c) (l : c≤N x₁ y₁) (k : c≤N x₂ y₂)
    (p : |m|≤C) (n : ℝ) :
    diff (m*invX x₁ y₁) (m*invY x₁ y₁) (n*invX x₂ y₂) (n*invY x₂ y₂) ≤
    (2*C^2/(c*c))*diff x₁ y₁ x₂ y₂+(2/c)*(m-n)^2 := by
  let a := invX x₁ y₁
  let b := invY x₁ y₁
  let r := invX x₂ y₂
  let t := invY x₂ y₂
  have y : diff (m*a) (m*b) (n*r) (n*t)≤
      2*m^2*diff a b r t+2*(m-n)^2*N r t := by
    unfold diff N
    linarith only [sq_nonneg (m*(a-r)-(m-n)*r),sq_nonneg (m*(b-t)-(m-n)*t)]
  refine y.trans (add_le_add ?_ ?_)
  · have z := pow_le_pow_left₀ (abs_nonneg _) p 2
    rw [sq_abs] at z
    unfold a b r t
    rw [inv_metric (q.trans_le l) (q.trans_le k),div_mul_eq_mul_div,←mul_div_assoc]
    apply div_le_div₀ (by unfold diff N; positivity) _ (by positivity)
      (mul_le_mul l k q.le (q.trans_le l).le)
    exact mul_le_mul_of_nonneg_right (by linarith only [z]) (pos _ _)
  unfold r t
  rw [inv_radius (q.trans_le k)]
  have e := one_div_le_one_div_of_le q k
  exact (mul_le_mul_of_nonneg_left e (show 0≤2*(m-n)^2 by positivity)).trans_eq (by ring)

end Planar
end Recovery

end

/-! ## Square-integrability and contraction of the length integral -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Planar
open Phase Phase.Time
variable {w z r l₁ : ℝ → ℝ} {x₁ x₂ y₁ y₂ m n : ℝ}

def Vec (f g : ℝ → ℝ) : Prop := Sq 1 f ∧ Sq 1 g

theorem square_sub (i : Sq 1 f) (j : Sq 1 g) :
    Sq 1 (fun s => f s-g s) := by
  refine ⟨i.1.sub j.1,?_⟩
  rw [show (fun s => (f s-g s)^2)=(fun s => f s^2+g s^2-2*(f s*g s))
    from funext fun _ => by ring]
  exact (i.2.add j.2).sub ((i.prod j).const_mul _)

def rad (f g : ℝ → ℝ) (s : ℝ) := radius (f s) (g s)

theorem Vec.radial_sq (i : Vec f g) : Sq 1 (rad f g) := by
  have v : IntervalIntegrable (fun x => (rad f g x)^2) volume 0 1 := by
    have h : (fun x => rad f g x^2)=(fun x => f x^2+g x^2) :=
      funext fun _ => Real.sq_sqrt (by positivity)
    rw [h]
    exact i.1.2.add i.2.2
  have y : AEStronglyMeasurable (rad f g) (volume.restrict (Ioc 0 1)) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (i.1.2.add i.2.2).1.aestronglyMeasurable
  have e := (memLp_two_iff_integrable_sq y).mpr v.1
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (e.integrable (by norm_num)),v⟩

theorem total_square (i : Sq 1 f) : total f^2≤total (fun x => f x^2) := by
  let k := total f
  have u := intervalIntegral.integral_mono_on zero_le_one
    (i.1.const_mul (2*k)) (i.2.add (intervalIntegrable_const (c:=k^2)))
    (fun s _ => by linarith only [sq_nonneg (f s-k)])
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add i.2 intervalIntegrable_const,intervalIntegral.integral_const,
    smul_eq_mul,sub_zero,one_mul] at u
  unfold k total at *
  linarith only [u]

def err (f g u v : ℝ → ℝ) := gap 1 f u+gap 1 g v

theorem diff_int (i : Vec f g) (j : Vec u v) :
    IntervalIntegrable (fun x => diff (f x) (g x) (u x) (v x)) volume 0 1 :=
  (square_sub i.1 j.1).2.add (square_sub i.2 j.2).2

theorem diff_total (i : Vec f g) (j : Vec u v) :
    total (fun x => diff (f x) (g x) (u x) (v x)) = err f g u v :=
  intervalIntegral.integral_add (square_sub i.1 j.1).2 (square_sub i.2 j.2).2

theorem length_error (i : Vec f g) (j : Vec u v) :
    (total (rad f g)-total (rad u v))^2≤err f g u v := by
  have q := square_sub i.radial_sq j.radial_sq
  rw [total, total,←intervalIntegral.integral_sub i.radial_sq.1 j.radial_sq.1,←diff_total i j]
  exact (total_square q).trans (intervalIntegral.integral_mono_on zero_le_one q.2
    (diff_int i j) (fun t _ => radial _ _ _ _))

end Planar
end Recovery

end

/-! ## Integral error under inversion at varying masses -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Planar
open Phase Phase.Time
variable {w z r l₁ : ℝ → ℝ} {x₁ x₂ y₁ y₂ m n : ℝ}

/-- V = m W / |W|², expressed in the inverse direction. -/
structure Inverts (c m : ℝ) (f g p q : ℝ → ℝ) : Prop where
  v : Vec f g
  stress : Vec p q
  law : ∀ᵐ s ∂volume.restrict (Ioc 0 1),c≤N (f s) (g s) ∧
    p s=m*invX (f s) (g s) ∧ q s=m*invY (f s) (g s)

theorem inverted {p q l r : ℝ → ℝ} (a : 0<c) (b : |m|≤C)
    (i : Inverts c m f g p q) (j : Inverts c n u v l r) :
    err p q l r≤(2*C^2/(c*c))*err f g u v+(2/c)*(m-n)^2 := by
  let D x := diff (f x) (g x) (u x) (v x)
  let K := 2*C^2/(c*c)
  have x : IntervalIntegrable (fun s => K*D s) volume 0 1 :=
    (diff_int i.v j.v).const_mul _
  have y : IntervalIntegrable (fun _ => (2/c)*(m-n)^2) volume 0 1 := intervalIntegrable_const
  have z := intervalIntegral.integral_mono_ae_restrict zero_le_one
    (diff_int i.stress j.stress) (x.add y)
  rw [intervalIntegral.integral_add x y,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,one_mul] at z
  rw [←diff_total i.stress j.stress,←diff_total i.v j.v]
  apply z
  rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc]
  filter_upwards [i.law,j.law] with t e d
  rw [e.2.1,e.2.2,d.2.1,d.2.2]
  exact inv_bound a e.1 d.1 b n

end Planar
end Recovery

end

/-! ## Uniform estimates with a common zero target -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Planar
open Phase Phase.Time
variable {w z r l₁ : ℝ → ℝ} {x₁ x₂ y₁ y₂ m n : ℝ}

variable {K : Set ℝ} {p q : ℕ → ℝ → ℝ}

theorem zero_iff : TendstoUniformlyOn p (fun _ => 0) atTop K ↔
    ∀ d : ℝ,0<d → ∀ᶠ n in atTop,∀ x∈K,|p n x|<d := by
  simp only [Metric.tendstoUniformlyOn_iff,Real.dist_eq,zero_sub,abs_neg]

theorem sum_zero (h : TendstoUniformlyOn p (fun _ => 0) atTop K)
    (k : TendstoUniformlyOn q (fun _ => 0) atTop K) :
    TendstoUniformlyOn (fun n x => p n x+q n x) (fun _ => 0) atTop K := by
  apply zero_iff.mpr
  intro d y
  filter_upwards [zero_iff.mp h _ (half_pos y),zero_iff.mp k _ (half_pos y)] with n v w
  intro x i
  linarith only [v x i,w x i,abs_add_le (p n x) (q n x)]

theorem uniform_moment (h : TendstoUniformlyOn q (fun _ => 0) atTop K)
    (v : ∀ᶠ n in atTop,∀ t∈K,p n t^2≤q n t) :
    TendstoUniformlyOn p (fun _ => 0) atTop K := by
  apply zero_iff.mpr
  intro d y
  filter_upwards [zero_iff.mp h _ (sq_pos_of_pos y),v] with n l k
  intro t i
  have m := (k t i).trans_lt ((le_abs_self _).trans_lt (l t i))
  nlinarith only [sq_abs (p n t),m,y]

theorem weighted_zero {r : ℕ → ℝ → ℝ} (a₁ : 0≤a) (b₁ : 0≤b)
    (h : TendstoUniformlyOn p (fun _ => 0) atTop K)
    (k : TendstoUniformlyOn q (fun _ => 0) atTop K)
    (v : ∀ᶠ n in atTop,∀ t∈K,|r n t|≤a*p n t+b*(q n t)^2) :
    TendstoUniformlyOn r (fun _ => 0) atTop K := by
  apply zero_iff.mpr
  intro d e
  let δ := d/(a+b+1)
  have z : 0<δ := by unfold δ;positivity
  filter_upwards [zero_iff.mp h _ z,zero_iff.mp k _ (Real.sqrt_pos.mpr z),v] with n u w g
  intro t i
  have l := (pow_le_pow_left₀ (abs_nonneg _) (w t i).le 2)
  rw [sq_abs,Real.sq_sqrt z.le] at l
  have f : δ*(a+b+1)=d := div_mul_cancel₀ _ (by positivity)
  linarith only [g t i,f,z,mul_le_mul_of_nonneg_left l b₁,
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (u t i).le) a₁]

end Planar
end Recovery

end

/-! ## Recovery of the vector length and the unnormalized stress -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Planar
open Phase Phase.Time
variable {w z r l₁ : ℝ → ℝ} {x₁ x₂ y₁ y₂ m n : ℝ}
namespace RecoveryLimit
open Evolution.Sequence
variable {a b C c β : ℝ} {K : Set ℝ} {D E M L : ℕ → ℝ → ℝ}
variable {e : ℕ → ℝ} {m₁ M₀ : ℝ → ℝ} {F U J G W H A B : ℕ → ℝ → ℝ → ℝ}
variable {X Y P Q R S : ℝ → ℝ → ℝ}

structure Pair (a b C : ℝ) (e : ℕ → ℝ) (E D : ℕ → ℝ → ℝ) (m₁ : ℝ → ℝ)
    (F U J G W H : ℕ → ℝ → ℝ → ℝ) (X Y P Q : ℝ → ℝ → ℝ) : Prop where
  one : Limit a b C e E D m₁ F U J
  two : Limit a b C e E D m₁ G W H
  x : Profile a b F X P
  y : Profile a b G Y Q

variable (w₁ : Pair a b C e E D m₁ F U J G W H X Y P Q)
include w₁

theorem Pair.vector (v : IsCompact K) (h : K ⊆ Ioo a b) :
    TendstoUniformlyOn (fun n t => err (J n t) (H n t) (P t) (Q t))
      (fun _ => 0) atTop K :=
  sum_zero (w₁.one.uniform_gap w₁.x v h) (w₁.two.uniform_gap w₁.y v h)

theorem Pair.coarse_length (v : IsCompact K) (h : K ⊆ Ioo a b) :
    TendstoUniformlyOn (fun n t => total (rad (J n t) (H n t))-total (rad (P t) (Q t)))
      (fun _ => 0) atTop K := by
  apply uniform_moment (w₁.vector v h)
  filter_upwards [w₁.one.high.eventually (gt_mem_nhds zero_lt_one)] with n l
  intro t i
  have r := right_mem_Icc.mpr l.le
  have y := Ioo_subset_Icc_self (h i)
  obtain ⟨p,_,_,p₁,_⟩ := (w₁.one.slab n).slice _ y 1 r
  obtain ⟨q,_,_,q₁,_⟩ := (w₁.two.slab n).slice _ y 1 r
  rw [p₁,q₁]
  exact length_error ⟨.of_cont p.dV.continuous.continuousOn,.of_cont q.dV.continuous.continuousOn⟩
    ⟨w₁.x.spatial _ (h i),w₁.y.spatial _ (h i)⟩

theorem Pair.full_stress (v : IsCompact K) (h : K ⊆ Ioo a b)
    (p : 0<c) (m : TendstoUniformlyOn M M₀ atTop K) (n : ∀ᶠ i in atTop,∀ t∈K,|M i t|≤C)
    (k : ∀ᶠ i in atTop,∀ t∈K,Inverts c (M i t) (J i t) (H i t) (A i t) (B i t))
    (l : ∀ t∈K,Inverts c (M₀ t) (P t) (Q t) (R t) (S t)) :
    TendstoUniformlyOn (fun i t => err (A i t) (B i t) (R t) (S t)) (fun _ => 0) atTop K := by
  have g : TendstoUniformlyOn (fun i t => M i t-M₀ t) (fun _ => 0) atTop K := by
    rw [zero_iff]
    intro d o
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp m d o] with i r
    intro t y
    rw [abs_sub_comm,←Real.dist_eq]
    exact r _ y
  apply weighted_zero (a:=2*C^2/(c*c)) (b:=2/c) (by positivity) (by positivity)
    (w₁.vector v h) g
  filter_upwards [n,k] with i u m
  intro t r
  rw [abs_of_nonneg (show 0≤err (A i t) (B i t) (R t) (S t) from add_nonneg
    (gap_pos zero_lt_one _ _) (gap_pos zero_lt_one _ _))]
  exact inverted p (u _ r) (m _ r) (l _ r)

end RecoveryLimit
end Planar
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Planar.inv_bound
#print axioms LengthGrowth.LongChords.Recovery.Planar.radial
#print axioms LengthGrowth.LongChords.Recovery.Planar.length_error
#print axioms LengthGrowth.LongChords.Recovery.Planar.inverted
#print axioms LengthGrowth.LongChords.Recovery.Planar.weighted_zero
#print axioms LengthGrowth.LongChords.Recovery.Planar.RecoveryLimit.Pair.full_stress
#print axioms LengthGrowth.LongChords.Recovery.Planar.RecoveryLimit.Pair.coarse_length
