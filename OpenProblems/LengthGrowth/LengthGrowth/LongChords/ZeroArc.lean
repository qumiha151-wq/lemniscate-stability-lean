import LengthGrowth.LongChords.ZeroSquareVelocity

/-! # Stress-weighted velocity on short spatial arcs -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

open Oscillation Oscillation.Rotor Average

variable {J : ℕ → ℝ → ℝ} {f g b₀ : ℝ → ℝ} {B : ℝ} {S : Set ℝ}

open Angular Equation

variable {L : Projection}

namespace Axis
variable (w : Axis K ε m)

theorem numerator (x) :
    ((3*w.energy x+ε^2)*w.N x+2*w.p x*w.T x)^2≤36*(w.square x+ε) := by
  have b : |(3*w.energy x+ε^2)*w.N x+2*w.p x*w.T x| ≤
      3*w.energy x+ε^2+2*|w.p x| := by
    have e := w.e_nn x
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (by positivity : 0≤3*w.energy x+ε^2)]
      exact mul_le_of_le_one_right (by positivity) (w.boundN x)
    · rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      exact mul_le_of_le_one_right (by positivity) (w.boundT x)
  have k := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at k
  have i : (ε^2)^2≤ε := by
    rw [←pow_mul]
    exact pow_le_of_le_one w.scale.le w.small (by decide)
  have f (a b c : ℝ) : (3*a+b+2*c)^2≤36*(a^2+b^2+c^2) := by
    linarith only [sq_nonneg (3*a-b),sq_nonneg (3*a-2*c),sq_nonneg (b-2*c),
      sq_nonneg a,sq_nonneg b,sq_nonneg c]
  refine k.trans ((f _ _ _).trans ?_)
  rw [sq_abs]
  unfold square stress2 energy
  linarith only [i]

theorem localized (a : ℝ) (x) :
    |a*w.U₀ x|^2 ≤ (a*w.loss x)*(a*(36*K^2)*(w.σ x+ε*w.g x)) := by
  let F := (3*w.energy x+ε^2)*w.N x+2*w.p x*w.T x
  have k := pow_le_pow_left₀ (one_div_nonneg.mpr w.mass.le) w.lower 2
  have u : (1/m)^2*F^2≤K^2*(36*(w.square x+ε)) :=
    mul_le_mul k (w.numerator x) (sq_nonneg _) (sq_nonneg _)
  rw [sq_abs]
  unfold U₀ loss σ
  convert! mul_le_mul_of_nonneg_left u
    (sq_nonneg (a*w.g x*w.f x)) using 1
  · unfold F;ring
  ring
end Axis

end

/-! ## Uniform short-arc estimate by the spatial virial identity -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

open Oscillation Oscillation.Rotor Average

variable {J : ℕ → ℝ → ℝ} {f g b₀ : ℝ → ℝ} {B : ℝ} {S : Set ℝ}

open Angular Equation

variable {L : Projection}

namespace Axis
variable (w : Axis K ε m)

def shortCost (K D : ℝ) := D*(36*K^2)*(D*(3*K^2+2*K))

theorem short (i : y∈Icc x (x+1)) (s : 0<a) (v : a+a*w.cost≤D) :
    (∫ t in x..y,|a*w.U₀ t|)^2≤shortCost K D*((y-x)+ε) := by
  have e := w.scale
  have k := w.nonneg
  have o := mul_nonneg s.le w.cost_nonneg
  have u : a≤D := (le_add_of_nonneg_right o).trans v
  have p := s.trans_le u
  have h := arc_square (g:=fun t => a*w.loss t)
    (l:=fun t => a*(36*K^2)*(w.σ t+ε*w.g t)) i.1
    (continuous_const.mul w.cU₀).abs (continuous_const.mul w.continuous_cost)
    (continuous_const.mul (w.cσ.add (continuous_const.mul w.cg)))
    (fun t => mul_nonneg s.le (w.loss_nn t)) (fun t =>
      mul_nonneg (by positivity) (add_nonneg (w.σ_nn t) (mul_nonneg e.le (w.pg' t).le)))
    (w.localized a) p (by
      rw [intervalIntegral.integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (w.loss_arc i) s.le).trans
        ((le_add_of_nonneg_left s.le).trans v))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (w.cσ.intervalIntegrable x y)
    ((w.cg.intervalIntegrable x y).const_mul ε),intervalIntegral.integral_const_mul] at h
  have r := mul_le_mul_of_nonneg_left (w.virial i) s.le
  have l := mul_le_mul_of_nonneg_left (w.length_arc i) (mul_nonneg s.le e.le)
  have j : a*((∫ t in x..y,w.σ t)+ε*(∫ t in x..y,w.g t)) ≤
      D*(3*K^2+2*K)*((y-x)+ε) := by
    have b := sub_nonneg.mpr i.1
    linarith only [r,l,mul_le_mul_of_nonneg_right u (mul_nonneg (sq_nonneg K) b),
      mul_le_mul_of_nonneg_right u (mul_nonneg (sq_nonneg K) e.le),
      mul_le_mul_of_nonneg_right u (mul_nonneg k e.le),
      mul_le_mul_of_nonneg_right v (mul_nonneg k e.le),mul_nonneg p.le (mul_nonneg k b),mul_nonneg p.le (mul_nonneg k e.le)]
  refine h.trans ?_
  unfold shortCost
  convert! mul_le_mul_of_nonneg_left j (show 0≤D*(36*K^2) by positivity) using 1 <;> ring
end Axis

end

/-! ## A pairing bound on one short interval -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

open Average
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {z₀ : ∀ n,Axis K (ρ n) (M₀ n)}

variable {G : ℝ → ℝ} {j : ℕ → ℕ}

open Dissipation.Gradient

structure ArcLimit (R : ℝ → ℝ) (C ε : ℝ) : Prop where
  ct : Continuous R
  small : 0<ε
  upper : ∀ a b : ℝ,b∈Icc a (a+1) → (∫ x in a..b,|R x|)^2≤C*((b-a)+ε)

theorem finite_limit {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    (u₁ : Cohort ps c) (L : Projection) (n) (i : s∈unitSeg) :
    ArcLimit (Angular.finiteR u₁ L n s) (Axis.shortCost (limitSize c M) (T+M^2)) (scale (k₁ n)) := by
  let w := Angular.frameAt u₁ L n s i
  have v : w.cost=(ps n).loss ((ps n).phys s) := Angular.frame_cost u₁ n s i
  rw [Angular.finite_eq u₁ L n i]
  refine ⟨continuous_const.mul w.cU₀,w.scale,fun a b j =>
    w.short j (Equation.alpha_positive (ps n) s) ?_⟩
  rw [v,time_budget]
  exact (ps n).span_up

theorem ArcLimit.cell (d : ArcLimit f C ε) (i : a<b) (l : b≤a+1)
    (s : Continuous g) (p : Major A g q) :
    (∫ x in a..b,|g x*f x|)≤
      ((∫ x in a..b,|g x|)/(b-a)+(q b-q a))*√(C*((b-a)+ε)) := by
  have r (x) (j : x∈Icc a b) : |g x|≤(∫ y in a..b,|g y|)/(b-a)+(q b-q a) := by
    rw [←sub_le_iff_le_add,le_div_iff₀ (sub_pos.mpr i),mul_comm]
    rw [←smul_eq_mul,←intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_on i.le intervalIntegrable_const (s.abs.intervalIntegrable _ _)
    intro t e
    have k : |g x-g t|≤q b-q a := by
      rcases le_total x t with o|o
      · rw [abs_sub_comm]
        exact (p.diff o).trans (sub_le_sub (p.mono e.2) (p.mono j.1))
      exact (p.diff o).trans (sub_le_sub (p.mono j.2) (p.mono e.1))
    linarith only [k,abs_sub_abs_le_abs_sub (g x) (g t)]
  have u := d.upper a b ⟨i.le,l⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le u)
    ((abs_nonneg _).trans (r a (left_mem_Icc.mpr i.le))))
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on i.le ((s.mul d.ct).abs.intervalIntegrable _ _)
    ((d.ct.abs.intervalIntegrable _ _).const_mul _)
  intro x j
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_mul_of_nonneg_right (r x j) (abs_nonneg _)

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.localized
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.short
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.finite_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.ArcLimit.cell
