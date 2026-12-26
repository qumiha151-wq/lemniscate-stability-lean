import SolitonClassification.NearMinimum.ChangeOfScale

/-! # The damped scalar equation for the axial difference -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Spiral
namespace Passage
namespace Compare
variable {d R t u : ℕ → ℝ} {w z : Family} {σ q B K U C ε : ℝ} {φ : ℕ → ℕ}

def stretch (w z : Family) (n : ℕ) := z.duration n/w.duration n
def jump (d : ℕ → ℝ) (w z : Family) (n : ℕ) :=
  gap (w.f n) (z.f n) (stretch w z n) (d n)

structure Comparison (d R : ℕ → ℝ) (w z : Family) (σ q B U K : ℝ) : Prop where
  left : Depart w σ q B
  right : Depart z σ q B
  radii : Radii d w.R z.R R U
  speeds : Speeds d w.a w.b z.a z.b R B K

structure Aligned (d R : ℕ → ℝ) (w z : Family) (σ q B U K : ℝ) : Prop
    extends Comparison d R w z σ q B U K where
  bound : ∀ᶠ n in atTop, Capped (jump d w z n) (envelope (w.duration n)) 0 (w.duration n) 1

theorem Comparison.sub (p : Comparison d R w z σ q B U K) (i : Tendsto φ atTop atTop) :
    Comparison (d ∘ φ) (R ∘ φ) (w.sub φ) (z.sub φ) σ q B U K :=
  ⟨p.left.sub i,p.right.sub i,⟨p.radii.far.comp i,p.radii.ratio.sub i⟩,
    ⟨p.speeds.far.comp i,p.left.dilation.comp i,p.right.dilation.comp i,
      i.eventually p.speeds.unit,p.speeds.scaled.sub i⟩⟩

namespace Aligned
variable (p : Aligned d R w z σ q B U K)
include p

theorem sub (i : Tendsto φ atTop atTop) :
    Aligned (d ∘ φ) (R ∘ φ) (w.sub φ) (z.sub φ) σ q B U K :=
  ⟨p.toComparison.sub i,i.eventually p.bound⟩

theorem ratio : Tendsto (stretch w z) atTop (𝓝 1) := p.radii.stretch.right

theorem rate : Tendsto (fun n => speed (stretch w z n) (d n)) atTop (𝓝 (4*U/3)) :=
  p.radii.speed_limit

theorem exact :
    ∀ᶠ n in atTop, Equations (w.f n) (z.f n) (stretch w z n) (d n)
        (w.a n) (w.b n) (z.a n) (z.b n) ∧
      (jump d w z n).total (w.duration n)=0 ∧ (jump d w z n).G 0=0 := by
  filter_upwards [p.left.section_data,p.right.section_data] with n a b
  refine ⟨⟨a.toFlow,b.toFlow,div_pos b.positive a.positive⟩,
    terminal a.positive a.end_sum b.end_sum _,?_⟩
  simp only [jump,gap,mul_zero,a.zero,b.zero,sub_self,zero_div]

end Aligned
end Compare
end Passage

end

/-! ## Stability of the two endpoint weights under changes of duration -/

section
open Spiral Excess
namespace Passage
namespace Compare

variable {f g z : Leg} {a b c d l r s t x y u v e L H q B C K κ σ τ ε : ℝ}

theorem tail_scale (a : 1/2≤l) (j : 0≤t) : tail (l*t)≤8*tail t := by
  have x : 0≤l := by linarith only [a]
  have y := mul_nonneg x j
  have m : χ (l*t)≤2*χ t := by
    apply le_of_sq_le_sq _ (mul_pos two_pos (χ_pos j)).le
    rw [χ_sq y,mul_pow,χ_sq j,←mul_div_assoc,div_le_div_iff₀
      (by positivity : (0:ℝ)<1000+l*t) (by positivity : (0:ℝ)<1000+t)]
    linarith only [mul_le_mul_of_nonneg_right a j,j]
  have b := pow_le_pow_left₀ (χ_pos y).le m 3
  rw [mul_pow,show (2:ℝ)^3=8 by norm_num] at b
  exact b

theorem other_end (p : 0<r) (s t : ℝ) : s-s/r*t=s/r*(r-t) := by
  rw [mul_sub,div_mul_cancel₀ _ p.ne']

theorem envelope_scale (p : 0<r) (a : 1/2≤s/r) (j : t∈Icc 0 r) :
    envelope s (s/r*t)≤8*envelope r t := by
  rw [envelope,envelope,other_end p,mul_add]
  exact add_le_add (tail_scale a j.1) (tail_scale a (sub_nonneg.mpr j.2))

theorem carries (p : 0<r) (a : 0≤s/r) (j : t∈Icc 0 r) : s/r*t∈Icc 0 s :=
  ⟨mul_nonneg a j.1,(mul_le_mul_of_nonneg_left j.2 a).trans_eq (div_mul_cancel₀ _ p.ne')⟩

theorem transfer (p : 0<r) (a : 1/2≤s/r) (b : 0≤C)
    (h : Capped g (envelope s) 0 s C) (j : t∈Icc 0 r) :
    √(g.size (s/r*t))≤8*C*envelope r t := by
  refine (h _ (carries p (by linarith only [a]) j)).trans ?_
  exact (mul_le_mul_of_nonneg_left (envelope_scale p a j) b).trans_eq (by ring)

end Compare
end Passage

end

/-! ## Uniform data on a pair of sections at equal fractions of their durations -/

section
open Spiral Excess
namespace Passage
namespace Compare

variable {f g z : Leg} {a b c d l r s t x y u v e L H q B C K κ σ τ ε : ℝ}

variable {A : ℝ}

structure Data (f g : Leg) (l d a b A B r C : ℝ) : Prop extends Equations f g l d a b A B where
  ratio : 1/2≤l
  gap_bound : Capped (gap f g l d) (envelope r) 0 r 1
  stretch : |speed l d|≤C
  second_a : |A|≤2
  first_small : ∀ t∈Icc 0 r, |f.F t|≤1
  other_small : ∀ t∈Icc 0 r, |g.k (l*t)|≤1 ∧ |g.G (l*t)|≤2
  other_cap : ∀ t∈Icc 0 r, √(g.size (l*t))≤C*envelope r t

theorem fixed_small (h : Small f r (2*q)) (k : q<ρ) (j : t∈Icc 0 r) :
    |f.k t|≤1 ∧ |f.F t|≤1 ∧ |f.G t|≤2 := by
  obtain ⟨a,_,b,c⟩ := h _ j
  have m := small_level k
  refine ⟨by linarith only [a,m],by linarith only [b,m],?_⟩
  rw [abs_le] at c ⊢
  constructor <;> linarith only [c,axial_nn j.1,axial_lt j.1,m]

end Compare
end Passage

open Excess Spiral
namespace Passage
namespace Compare
variable {d R t u : ℕ → ℝ} {w z : Family} {σ q B K U C ε : ℝ} {φ : ℕ → ℕ}

namespace Aligned
variable (p : Aligned d R w z σ q B U K)
include p

theorem data :
    ∃ C>0, ∀ᶠ n in atTop, Data (w.f n) (z.f n) (stretch w z n) (d n)
      (w.a n) (w.b n) (z.a n) (z.b n) (w.duration n) C := by
  obtain ⟨K,y,k⟩ := p.right.enclosed
  let H := max (8*K) (|4*U/3|+1)
  have l : |4*U/3| < H := (lt_add_one _).trans_le (le_max_right _ _)
  refine ⟨H,(abs_nonneg _).trans_lt l,?_⟩
  filter_upwards [p.exact,p.bound,k,p.rate.abs.eventually_lt_const l,
    p.ratio.eventually_const_lt (by norm_num : (1:ℝ)/2<1),p.left.section_data,
    p.right.section_data,p.right.dilation.abs.eventually_lt_const
      (by norm_num : |(1:ℝ)| < 2)] with n a b h m t g i r
  have q := g.positive
  refine ⟨a.1,t.le,b,m.le,r.le,fun _ j =>
    (fixed_small g.small p.left.small.2 j).2.1,?_,?_⟩
  · intro x j
    have v := fixed_small i.small p.left.small.2 (carries q a.1.pos.le j)
    exact ⟨v.1,v.2.2⟩
  intro x j
  exact (transfer q t.le y.le h j).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (envelope_pos j).le)

end Aligned
end Compare
end Passage

end

/-! ## An integrable bound for the source of the axial secant -/

section
open Spiral Excess
namespace Passage
namespace Compare

variable {f g z : Leg} {a b c d l r s t x y u v e L H q B C K κ σ τ ε : ℝ}

theorem clock_product (a : 1/2≤l) (j : t∈Icc 0 r) :
    ν t*ν (l*t)≤2*envelope r t := by
  have y : 0≤l := by linarith only [a]
  have m : ν (l*t)≤2*ν t := by
    rw [ν,ν,←one_div,←div_eq_mul_inv]
    rw [div_le_div_iff₀ (base_pos (mul_nonneg y j.1)) (base_pos j.1)]
    unfold base
    linarith only [mul_le_mul_of_nonneg_right a j.1]
  have n := decay_scale j.1
  calc
    _ ≤ χ t^2*(2*χ t^2) := mul_le_mul n
      (m.trans (mul_le_mul_of_nonneg_left n two_pos.le)) (positive (mul_nonneg y j.1)).le
        (sq_nonneg _)
    _ = 2*tail t*χ t := by unfold tail;ring
    _ ≤ 2*tail t := mul_le_of_le_one_right
      (mul_nonneg two_pos.le (tail_pos j.1).le) (χ_bound j.1)
    _ ≤ _ := mul_le_mul_of_nonneg_left (left_bound j) two_pos.le

theorem diff_bound (a : 1/2≤l) (j : t∈Icc 0 r) (m : |speed l d|≤C) :
    |diff l d t|≤C*(2*envelope r t) := by
  have y : 0≤l := by linarith only [a]
  rw [diff,mul_assoc,abs_mul,abs_of_pos (mul_pos (positive j.1)
    (positive (mul_nonneg y j.1)))]
  exact mul_le_mul m (clock_product a j)
    (mul_nonneg (positive j.1).le (positive (mul_nonneg y j.1)).le) ((abs_nonneg _).trans m)

theorem normalize_terms {A : ℝ} (m : Data f g l d a b A B r C) (j : t∈Icc 0 r) :
    |f.F t*(gap f g l d).k t|≤envelope r t ∧
    |g.k (l*t)*(gap f g l d).F t|≤envelope r t ∧
    |speed l d*g.k (l*t)*g.F (l*t)|≤C*(C*envelope r t) ∧
    |diff l d t*(A-g.G (l*t))|≤C*(2*envelope r t)*4 := by
  obtain ⟨k,_,v⟩ := m.gap_bound.components j
  rw [one_mul] at k v
  obtain ⟨y,z⟩ := m.other_small _ j
  have h : |g.F (l*t)|≤C*envelope r t := by
    rw [←Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt (show g.F (l*t)^2≤g.size (l*t) from
      le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _)))).trans (m.other_cap _ j)
  have c := (abs_nonneg _).trans m.stretch
  have q : |A-g.G (l*t)|≤4 := (abs_sub _ _).trans (by linarith only [m.second_a,z])
  simp only [abs_mul]
  refine ⟨(mul_le_of_le_one_left (abs_nonneg _) (m.first_small _ j)).trans k,
    (mul_le_of_le_one_left (abs_nonneg _) y).trans v,?_,?_⟩
  · exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) y).trans m.stretch)
      h (abs_nonneg _) c
  exact mul_le_mul (diff_bound m.ratio j m.stretch) q (abs_nonneg _)
    (mul_nonneg c (mul_pos two_pos (envelope_pos j)).le)

end Compare
end Passage

end

/-! ## The axial difference obeys a scalar damped equation -/

section
open Spiral Excess
namespace Passage
namespace Compare

variable {f g z : Leg} {a b c d l r s t x y u v e L H q B C K κ σ τ ε : ℝ}

structure Damped (z : ℝ → ℝ) (r B C : ℝ) : Prop where
  bias : 0≤B
  size : 0≤C
  ode : ∀ t∈Icc 0 r, ∃ y, HasDerivAt z y t ∧
    |y+ν t*z t|≤B*ν t+C*envelope r t

theorem Data.damped {A : ℝ} (m : Data f g l d a b A B r C) :
    Damped (gap f g l d).G r |(A-a)/d| (2+C^2+8*C) := by
  have c := (abs_nonneg _).trans m.stretch
  refine ⟨abs_nonneg _,by positivity,?_⟩
  intro t j
  obtain ⟨i,h,k,p⟩ := normalize_terms m j
  have w : |ν t*((A-a)/d)|=|(A-a)/d| * ν t := by
    rw [abs_mul,abs_of_pos (positive j.1),mul_comm]
  have x := (abs_le.mp w.le)
  refine ⟨_,m.dG j.1,?_⟩
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp i,abs_le.mp h,abs_le.mp k,abs_le.mp p,x]

end Compare
end Passage

open Excess Spiral
namespace Passage
namespace Compare
variable {d R t u : ℕ → ℝ} {w z : Family} {σ q B K U C ε : ℝ} {φ : ℕ → ℕ}

namespace Aligned
variable (p : Aligned d R w z σ q B U K)
include p

theorem damped :
    ∃ H≥0, ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Damped (jump d w z n).G (w.duration n) (b n) H := by
  obtain ⟨C,a,c⟩ := p.data
  have i := p.speeds.speed.real.abs
  rw [abs_zero] at i
  exact ⟨2+C^2+8*C,by positivity,_,i,c.mono fun _ m => m.damped⟩

end Aligned
end Compare
end Passage

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.exact
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.sub
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.transfer
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.data
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.normalize_terms
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.damped
