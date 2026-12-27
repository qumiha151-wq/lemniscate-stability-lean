import LengthGrowth.LongChords.SecondChords

/-! # Quadratic truncation for velocity pairings -/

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

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

theorem integral_one (f : ℝ → ℝ) : total f=∫ x,f x ∂clockVol :=
  intervalIntegral.integral_of_le zero_le_one

theorem int_one : IntervalIntegrable f volume 0 1 ↔ Integrable f clockVol :=
  intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one

def tailProd (ε : ℝ) (f g : ℝ → ℝ) (x) := max (|f x*g x|-ε*f x^2) 0

theorem tail_int (a : Phase.Sq 1 f) (b : Phase.Sq 1 g) (ε) :
    Integrable (tailProd ε f g) clockVol :=
  ((int_one.mp (a.prod b)).abs.sub ((int_one.mp a.2).const_mul ε)).pos_part

theorem tail_bound (e : 0<ε) (f g x) : ‖tailProd ε f g x‖≤g x^2/ε := by
  rw [tailProd,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  apply max_le _ (by positivity)
  rw [le_div_iff₀ e,abs_mul]
  nlinarith only [sq_abs (g x),sq_nonneg (ε*|f x|-|g x|/2),
    sq_abs (f x),congrArg (fun u => ε^2*u) (sq_abs (f x)),sq_nonneg (g x)]

theorem tail_major (a : Phase.Sq 1 f) (b : Phase.Sq 1 g) (ε) :
    |pair f g|≤(∫ x,tailProd ε f g x ∂clockVol)+ε*total (fun x => f x^2) := by
  have i := (int_one.mp a.2).const_mul ε
  have j := tail_int a b ε
  rw [integral_one,←integral_const_mul,←integral_add j i]
  apply (total_abs _).trans
  rw [integral_one]
  apply integral_mono (int_one.mp (a.prod b)).abs (j.add i)
  intro x
  exact sub_le_iff_le_add.mp (le_max_left _ _)

theorem weak_zero {ι : Type*} {p : Filter ι} [p.IsCountablyGenerated] {F : ι → ℝ → ℝ}
    (a : ∀ᶠ n in p,Phase.Sq 1 (F n)) (b : Phase.Sq 1 g)
    (c : ∀ᶠ n in p,total (fun x => F n x^2)≤K)
    (u : ∀ᵐ x ∂clockVol,Tendsto (fun n => F n x) p (𝓝 0)) :
    Tendsto (fun n => pair (F n) g) p (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε j
  let δ := (ε/2)/(|K|+1)
  have i : 0<δ := by unfold δ;positivity
  have z : Tendsto (fun n => ∫ x,tailProd δ (F n) g x ∂clockVol) p (𝓝 0) := by
    rw [←show (∫ _ : ℝ,(0:ℝ) ∂clockVol)=0 from integral_zero ..]
    apply tendsto_integral_filter_of_dominated_convergence (fun x => g x^2/δ)
      (a.mono fun _ e => (tail_int e b δ).aestronglyMeasurable)
      (Eventually.of_forall fun _ => Eventually.of_forall (tail_bound i _ _))
      ((int_one.mp b.2).div_const δ)
    filter_upwards [u] with x t
    simpa only [zero_mul,abs_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,sub_zero,max_self] using!
      (((t.mul_const (g x)).abs.sub ((t.pow 2).const_mul δ)).max (tendsto_const_nhds (x:=(0:ℝ))))
  filter_upwards [a,c,z.eventually (gt_mem_nhds (half_pos j))] with n e l v
  rw [dist_zero_right,Real.norm_eq_abs]
  apply (tail_major e b δ).trans_lt
  have f : δ*(|K|+1)=ε/2 := div_mul_cancel₀ _ (by positivity)
  have w := mul_le_mul_of_nonneg_left (l.trans ((le_abs_self K).trans
    (le_add_of_nonneg_right zero_le_one))) i.le
  linarith only [f,w,v]

end Balance
end Material
end Recovery

end

/-! ## Square bounds and weak limits against the actual velocity -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

def energy₁ (f : ℝ → ℝ) := total (fun x => f x^2)

theorem energy_nonneg (f) : 0≤energy₁ f :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)

theorem energy_sub (a : Phase.Sq 1 f) (b : Phase.Sq 1 g) :
    energy₁ (fun x => f x-g x)≤2*(energy₁ f+energy₁ g) := by
  unfold energy₁ total
  rw [←intervalIntegral.integral_add a.2 b.2,←intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on zero_le_one (square_sub a b).2 ((a.2.add b.2).const_mul _)
    (fun x _ => by nlinarith only [sq_nonneg (f x+g x)])

theorem weak_limit {ι : Type*} {p : Filter ι} [p.IsCountablyGenerated] {F : ι → ℝ → ℝ}
    (a : ∀ᶠ n in p,Phase.Sq 1 (F n)) (b : Phase.Sq 1 g)
    (c : ∀ᶠ n in p,energy₁ (F n)≤K)
    (e : Phase.Sq 1 f)
    (u : ∀ᵐ x ∂clockVol,Tendsto (fun n => F n x) p (𝓝 (f x))) :
    Tendsto (fun n => pair (F n) g) p (𝓝 (pair f g)) := by
  let A := fun n x => F n x-f x
  have v := weak_zero (F:=A) (K:=2*(K+energy₁ f)) (a.mono fun _ i => square_sub i e) b
    ((a.and c).mono fun _ i => (energy_sub i.1 e).trans
      (mul_le_mul_of_nonneg_left (add_le_add i.2 le_rfl) (by norm_num)))
    (u.mono fun x y => by simpa [A] using y.sub_const (f x))
  have w := v.add_const (pair f g)
  rw [zero_add] at w
  apply w.congr'
  filter_upwards [a] with n i
  simp only [A,pair,sub_mul,intervalIntegral.integral_sub (i.prod b) (e.prod b),sub_add_cancel]

theorem pair_size (a : Phase.Sq 1 f) (b : Phase.Sq 1 g) :
    |pair f g|≤energy₁ f+energy₁ g := by
  apply (total_abs _).trans
  unfold energy₁ total
  rw [←intervalIntegral.integral_add a.2 b.2]
  apply intervalIntegral.integral_mono_on zero_le_one (a.prod b).abs (a.2.add b.2)
  intro x _
  rw [abs_mul]
  nlinarith only [sq_nonneg (|f x|-|g x|),sq_abs (f x),sq_abs (g x),sq_nonneg (f x),sq_nonneg (g x)]

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.integral_one
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.int_one
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.tail_int
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.tail_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.tail_major
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.weak_zero
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.energy_nonneg
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.energy_sub
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.weak_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.pair_size
