import SolitonClassification.NearMinimum.NonlinearControl

/-! # The exponential two-end estimate at the scale selected by the wave -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral Excess
namespace Passage

variable {p : Profile} {c d e x y s t u v R L H A K σ τ q : ℝ}

variable {l r B C ε : ℝ} {f g : Leg} {h : ℝ → ℝ}

variable {a b : ℝ}

def decay (s : ℝ) := Real.exp (-s/32)
def sides (r s : ℝ) := decay s+decay (r-s)
def slab (r H b t : ℝ) := H*sides r t+|b| * ν t

theorem decay_pos (s : ℝ) : 0<decay s := Real.exp_pos _
theorem decay_anti : Antitone decay := by
  intro x y i
  apply Real.exp_le_exp.mpr
  linarith
@[simp] theorem decay_zero : decay 0=1 := by simp [decay]
theorem decay_d (s : ℝ) : HasDerivAt decay (-decay s/32) s := by
  apply (((hasDerivAt_id' s).neg.div_const 32).exp).congr_deriv
  simp only [decay,Pi.neg_apply];ring

theorem sides_pos (r t : ℝ) : 0<sides r t := add_pos (decay_pos _) (decay_pos _)

theorem sides_d (r t : ℝ) :
    HasDerivAt (sides r) ((decay (r-t)-decay t)/32) t := by
  apply ((decay_d t).add ((decay_d (r-t)).comp t ((hasDerivAt_id' t).const_sub r))).congr_deriv
  ring

theorem slab_weight (u : Late l) (p : 0<H) (r b : ℝ) : Weight (slab r H b) l r := by
  constructor
  · intro t j
    exact add_pos_of_pos_of_nonneg (mul_pos p (sides_pos r t))
      (mul_nonneg (abs_nonneg _) (positive (u.nn.trans j.1)).le)
  intro t j
  have k := u.nn.trans j.1
  refine ⟨_,((sides_d r t).const_mul H).add ((dν k).const_mul |b|),?_⟩
  have h : |(decay (r-t)-decay t)/32|≤sides r t/16 := by
    rw [abs_le,sides]
    constructor <;> linarith only [decay_pos (r-t),decay_pos t]
  have d : |-(4/3)*ν t^2|≤ν t/16 := by
    rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (ν t)),abs_of_pos
      (by norm_num : (0:ℝ)<4/3)]
    nlinarith only [u.clock t j.1,positive k]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos p,abs_mul |b|,abs_abs,slab]
  linarith only [mul_le_mul_of_nonneg_left h p.le,
    mul_le_mul_of_nonneg_left d (abs_nonneg b)]

end Passage

end

/-! ## Exponential tails plus a term linear in the true rotation speed -/

section
open Spiral Excess
namespace Passage

variable {p : Profile} {c d e x y s t u v R L H A K σ τ q : ℝ}

variable {l r B C ε : ℝ} {f g : Leg} {h : ℝ → ℝ}

variable {a b : ℝ}

def constant (l : ℝ) := 4/decay l

theorem constant_pos (l : ℝ) : 0<constant l := div_pos (by norm_num) (decay_pos _)

theorem constant_ge (i : 0≤l) : 1≤constant l := by
  rw [constant,le_div_iff₀ (decay_pos _),one_mul]
  linarith only [decay_anti i,decay_zero]

theorem Section.exponential (s : Section f a b r σ q) (q₀ : 0<q) (q₁ : q<ρ)
    (i : σ^2=1) (u : Late l) (m : l≤r) :
    Capped f (slab r (constant l*q) b) 0 r 20 := by
  have y := mul_pos (constant_pos l) q₀
  have early (t : ℝ) (j : t∈Icc 0 r) (k : t≤l) :
      √(f.size t)≤slab r (constant l*q) b t := by
    have h : 4*q=constant l*q*decay l := by
      rw [constant];have := decay_pos l;field_simp
    refine (s.small.norm_le j).trans ?_
    rw [h]
    exact (mul_le_mul_of_nonneg_left ((decay_anti k).trans
      (le_add_of_nonneg_right (decay_pos _).le)) y.le).trans
        (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (Passage.positive j.1).le))
  have z : |f.total r|≤1*slab r (constant l*q) b r := by
    rw [s.end_sum,abs_mul,show |σ|=1 by rw [←Real.sqrt_sq_eq_abs,i,Real.sqrt_one],
      one_mul,abs_of_pos q₀,one_mul,slab,sides,sub_self,decay_zero]
    have h := le_mul_of_one_le_left q₀.le (constant_ge u.nn)
    exact (h.trans (le_mul_of_one_le_right y.le (le_add_of_nonneg_left
      (decay_pos _).le))).trans (le_add_of_nonneg_right
        (mul_nonneg (abs_nonneg _) (Passage.positive s.positive.le).le))
  have k := s.toFlow.segment s.small q₁ u m (slab_weight u y r b) zero_le_one
    (by rw [one_mul];exact early _ ⟨u.nn,m⟩ le_rfl) z (by
      intro t j
      rw [one_mul,abs_mul,abs_of_pos (Passage.positive (u.nn.trans j.1))]
      exact le_add_of_nonneg_left (mul_pos y (sides_pos _ _)).le)
  rw [mul_one] at k
  intro t j
  rcases le_total l t with v|v
  · exact k _ ⟨v,j.2⟩
  exact (early _ j v).trans (le_mul_of_one_le_left
    ((Real.sqrt_nonneg _).trans (early _ j v)) (by norm_num))

theorem Depart.exponential {w : Family} (s : Depart w σ q B) :
    ∃ K>0, ∀ᶠ n in atTop, ∀ t∈Icc 0 (w.duration n),
      √((w.f n).size t)≤K*q*(decay t+decay (w.duration n-t))+20*|w.b n| * ν t := by
  obtain ⟨l,a⟩ := late_exists
  refine ⟨20*constant l,mul_pos (by norm_num) (constant_pos l),?_⟩
  filter_upwards [s.section_data,s.long.eventually (eventually_ge_atTop l)] with n g v t j
  refine (g.exponential s.small.1 s.small.2 s.sign a v t j).trans_eq ?_
  unfold slab sides;ring

end Passage

end

/-! ## The two actual candidates satisfy the weighted bound at the phase scale -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


variable {C H : ℝ}
open Ray (endTime density waveHeight)

variable {j : ℕ → ℝ}

open Passage

def weightAt (n : ℕ) (L t : ℝ) := sides L t+√(delta n)*ν t

def Estimate (w : Family) (N : ℕ → ℕ) (q C : ℝ) :=
  ∀ᶠ n in atTop, Capped (w.f n) (weightAt (N n) (w.duration n))
      0 (w.duration n) (C*(q+√(delta (N n))))

theorem delta_nn (n : ℕ) : 0≤delta n := Real.rpow_nonneg (star_nonneg n) _

theorem bounded_speed {N : ℕ → ℕ} {B : ℝ} (m : Tendsto (fun n => star (N n)) atTop atTop)
    (h : Tendsto (fun n => rotation (P n) (N n)) atTop (𝓝 B)) :
    ∃ C>0, ∀ᶠ n in atTop, |(P n).b|≤C*delta (N n) := by
  have l : |B| < |B|+1 := lt_add_one _
  refine ⟨_,(abs_nonneg B).trans_lt l,?_⟩
  filter_upwards [m.eventually (eventually_gt_atTop 0),h.abs.eventually_lt_const l] with n k a
  have i : 0<delta (N n) := Real.rpow_pos_of_pos k _
  rw [rotation,abs_div,abs_of_pos i] at a
  exact (div_le_iff₀ i).mp a.le

theorem estimate {w : Family} {N : ℕ → ℕ} {B : ℝ} (g : Depart w σ q B)
    (p : ∀ᶠ n in atTop, |w.b n|≤C*delta (N n)) :
    ∃ K>0, Estimate w N q K := by
  obtain ⟨K,a,k⟩ := g.exponential
  let H := max K (20*C)
  have d := a.trans_le (le_max_left K (20*C))
  refine ⟨H,d,?_⟩
  filter_upwards [k,p] with n m b t j
  refine (m t j).trans ?_
  have f : K*q≤H*q := mul_le_mul_of_nonneg_right (le_max_left _ _) g.small.1.le
  have h : 20*|w.b n|≤H*√(delta (N n))*√(delta (N n)) := by
    rw [mul_assoc,Real.mul_self_sqrt (delta_nn _)]
    exact (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤20)).trans (by
      rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_right _ _) (delta_nn _))
  have y := mul_le_mul_of_nonneg_right f (sides_pos (w.duration n) t).le
  have u := mul_le_mul_of_nonneg_right h (Passage.positive j.1).le
  change K*q*sides _ _+_≤_
  unfold weightAt
  have z := Real.sqrt_nonneg (delta (N n))
  linarith only [y,u,mul_nonneg (mul_nonneg (mul_nonneg d.le g.small.1.le) z)
    (Passage.positive j.1).le,mul_nonneg (mul_nonneg d.le z) (sides_pos (w.duration n) t).le]

end Radial

end

/-! ## The weighted estimate on both true legs with one constant -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


variable {C H : ℝ}
open Ray (endTime density waveHeight)

variable {j : ℕ → ℝ}

open Passage

theorem Estimate.mono {w : Family} {N : ℕ → ℕ} {K : ℝ}
    (e : Estimate w N q C) (p : 0≤q) (b : C≤K) : Estimate w N q K := by
  filter_upwards [e] with n k t j
  have l := sides_pos (w.duration n) t
  have h := Passage.positive j.1
  have i : 0≤weightAt (N n) (w.duration n) t :=
    add_nonneg l.le (mul_nonneg (Real.sqrt_nonneg _) h.le)
  exact (k t j).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right b (add_nonneg p (Real.sqrt_nonneg _))) i)

namespace CutPair
variable (c : CutPair P Y W y f r v w σ τ q u j)
include c

theorem weighted (h : q<ρ) :
    ∃ C>0, Estimate (family P y 1 u) (labels P u j) q C ∧
      Estimate (family P y (-1) j) (labels P u j) q C := by
  obtain ⟨a,b,_⟩ := c.radial_problems h
  obtain ⟨K,_,w⟩ := bounded_speed c.higher c.pitch_limit
  obtain ⟨C,m,p⟩ := estimate a w
  obtain ⟨D,_,r⟩ := estimate b w
  exact ⟨max C D,m.trans_le (le_max_left _ _),
    p.mono c.left.level.le (le_max_left _ _),r.mono c.left.level.le (le_max_right _ _)⟩

end CutPair
end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.slab_weight
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Section.exponential
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Depart.exponential
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.estimate
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.CutPair.weighted
