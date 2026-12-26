import SolitonClassification.NearMinimum.IntegrableWeight

/-! # Pointwise radial control independent of the total time -/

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

structure Late (l : ℝ) : Prop where
  nn : 0≤l
  clock : ∀ t≥l, ν t≤1/1000
  position : ∀ t≥l, |axial t-1|≤1/1000

theorem late_exists : ∃ l, Late l := by
  have a := base_top.inv_tendsto_atTop
  have b := (axial_end.sub_const 1).abs
  rw [sub_self,abs_zero] at b
  obtain ⟨l,m⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((a.eventually_lt_const (by norm_num : (0:ℝ)<1/1000)).and
    (b.eventually_lt_const (by norm_num : (0:ℝ)<1/1000)))).exists_forall_of_atTop
  exact ⟨l,(m l le_rfl).1,fun _ i => (m _ i).2.1.le,fun _ i => (m _ i).2.2.le⟩

theorem tail_anti (i : 0≤s) (k : s≤t) : tail t≤tail s := by
  have a : 1000/(1000+t)≤(1000:ℝ)/(1000+s) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  exact pow_le_pow_left₀ (χ_pos (i.trans k)).le (Real.sqrt_le_sqrt a) _

theorem small_level (h : q<ρ) : 2*q≤1/1000 := by unfold ρ at h; linarith

theorem Small.late (m : Small f r (2*q)) (k : q<ρ) (u : Late l) (j : t∈Icc l r) :
    |f.k t|≤1/1000 ∧ |f.G t-1|≤2/1000 := by
  obtain ⟨b,_,_,d⟩ := m _ ⟨u.nn.trans j.1,j.2⟩
  refine ⟨b.trans (small_level k),?_⟩
  exact (abs_sub_le _ (axial t) _).trans (by
    linarith only [d,small_level k,u.position t j.1])

theorem Small.norm_le (m : Small f r (2*q)) (j : t∈Icc 0 r) :
    √(f.size t)≤4*q := by
  obtain ⟨b,c,d,_⟩ := m _ j
  have z {x : ℝ} (p : |x|≤2*q) : x^2≤(2*q)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) p 2
  rw [Real.sqrt_le_iff]
  exact ⟨by linarith only [b,abs_nonneg (f.k t)],by unfold Leg.size; linarith only [z b,z c,z d,sq_nonneg q]⟩

end Passage

end

/-! ## The actual nonlinear errors fit the weighted linear estimate -/

section
open Spiral Excess
namespace Passage

variable {p : Profile} {c d e x y s t u v R L H A K σ τ q : ℝ}

variable {l r B C ε : ℝ} {f g : Leg} {h : ℝ → ℝ}

variable {a b : ℝ}

theorem Flow.continuous (g : Flow f a b) (p : 0≤l) : ContinuousOn f.size (Icc l r) := by
  intro t j
  have u := p.trans j.1
  have x := ((g.dk t u).continuousAt.pow 2).add ((g.dv t u).continuousAt.pow 2)
  exact (x.add ((g.dF t u).continuousAt.pow 2)).continuousWithinAt

theorem Flow.forced (g : Flow f a b) (m : Small f r (2*q)) (k : q<ρ)
    (u : Late l) (w : Weight h l r) (z : 0≤B) (n : ∀ t∈Icc l r, |b*ν t|≤B*h t)
    (p : 0≤C) (v : Capped f h l r C) :
    Forced f h l r (B+C/20) := by
  refine ⟨by positivity,?_⟩
  intro t j
  have l := u.nn.trans j.1
  have e := w.pos t j
  have x := positive l
  have a := u.clock t j.1
  obtain ⟨c,d⟩ := m.late k u j
  obtain ⟨h,i,o⟩ := v.components j
  refine ⟨-(ν t*f.k t/3),-(f.k t^2/2*f.k t)-2*ν t*f.v t/3,
    (f.G t-1)*f.k t-ν t*f.F t-b*ν t,
    (g.dk t l).congr_deriv (by ring),(g.dv t l).congr_deriv (by ring),
    (g.dF t l).congr_deriv (by ring),?_,?_,?_⟩
  · rw [abs_neg,abs_div,abs_mul,abs_of_pos x,abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith only [mul_le_mul a h (abs_nonneg _) (by norm_num),mul_nonneg z e.le,mul_nonneg p e.le]
  · have q : |f.k t^2/2|≤1/1000 := by
      rw [abs_of_nonneg (by positivity : 0≤f.k t^2/2)]
      nlinarith only [c,abs_nonneg (f.k t),sq_abs (f.k t)]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg,abs_mul,abs_div (2*ν t*f.v t) 3,abs_mul,abs_mul,abs_of_pos x,
      abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith only [mul_le_mul q h (abs_nonneg _) (by norm_num),
      mul_le_mul a i (abs_nonneg _) (by norm_num),mul_nonneg z e.le,mul_nonneg p e.le]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  rw [abs_mul,abs_mul,abs_of_pos x]
  have b₀ := n t j
  linarith only [mul_le_mul d h (abs_nonneg _) (by norm_num),b₀,
    mul_le_mul a o (abs_nonneg _) (by norm_num),mul_nonneg p e.le]

theorem Flow.segment (g : Flow f a b) (m : Small f r (2*q)) (k : q<ρ)
    (u : Late l) (j : l≤r) (w : Weight h l r) (z : 0≤B)
    (init : √(f.size l)≤B*h l) (term : |f.total r|≤B*h r)
    (n : ∀ t∈Icc l r, |b*ν t|≤B*h t) : Capped f h l r (20*B) :=
  absorb w j (g.continuous u.nn) z init term (fun _ => g.forced m k u w z n)

end Passage

end

/-! ## A length-independent nonlinear bound for every radial leg -/

section
open Spiral Excess
namespace Passage

variable {p : Profile} {c d e x y s t u v R L H A K σ τ q : ℝ}

variable {l r B C ε : ℝ} {f g : Leg} {h : ℝ → ℝ}

variable {a b : ℝ}

theorem Section.enclosed (s : Section f a b r σ q) (q₀ : 0<q) (q₁ : q<ρ)
    (i : σ^2=1) (u : Late l) (m : l≤r) (w : |b*scale r^2|≤B)
    (p : 4*q≤B*tail l) : Capped f (envelope r) 0 r (20*B) := by
  have y := (abs_nonneg _).trans w
  have e : q≤B := by
    have z := mul_le_mul_of_nonneg_left (tail_le u.nn) y
    linarith only [z,p,q₀]
  have h (t : ℝ) (j : t∈Icc 0 r) (k : t≤l) : √(f.size t)≤B*envelope r t :=
    (s.small.norm_le j).trans
      (p.trans (mul_le_mul_of_nonneg_left ((tail_anti j.1 k).trans (left_bound j)) y))
  have z : |f.total r|≤B*envelope r r := by
    rw [s.end_sum,abs_mul,show |σ|=1 by rw [←Real.sqrt_sq_eq_abs,i,Real.sqrt_one],
      one_mul,abs_of_pos q₀]
    exact e.trans (le_mul_of_one_le_right y (end_bound s.positive.le))
  have k := s.toFlow.segment s.small q₁ u m (weight u.nn r) y
    (h _ ⟨u.nn,m⟩ le_rfl) z (fun _ j => by
      have x := Icc_subset_Icc u.nn le_rfl j
      exact (rotation_le x b).trans (mul_le_mul_of_nonneg_right w (envelope_pos x).le))
  intro t j
  rcases le_total l t with v|v
  · exact k _ ⟨v,j.2⟩
  exact (h _ j v).trans (mul_le_mul_of_nonneg_right (by linarith only [y]) (envelope_pos j).le)

theorem Depart.enclosed {w : Family} (s : Depart w σ q B) :
    ∃ C>0, ∀ᶠ n in atTop, Capped (w.f n) (envelope (w.duration n)) 0 (w.duration n) C := by
  obtain ⟨l,a⟩ := late_exists
  let K := max (|B|+1) (4*q/tail l)
  have h : |B|<K := (lt_add_one _).trans_le (le_max_left _ _)
  have y := (abs_nonneg _).trans_lt h
  have p : 4*q≤K*tail l := (div_le_iff₀ (tail_pos a.nn)).mp (le_max_right _ _)
  refine ⟨20*K,by positivity,?_⟩
  filter_upwards [s.section_data,s.long.eventually (eventually_ge_atTop l),
    s.speed.abs.eventually_lt_const h] with n g k v
  exact g.enclosed s.small.1 s.small.2 s.sign a k v.le p

end Passage

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.late_exists
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Small.late
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Flow.forced
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Section.enclosed
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Depart.enclosed
