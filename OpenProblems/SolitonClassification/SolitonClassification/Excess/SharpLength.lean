import SolitonClassification.Excess.UnitComparison

/-! # The optimal closed-period lower coefficient for both signs at prescribed counts -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

open Spiral
variable {σ τ : ℝ}

theorem sharp_counts :
    ∃ (N : ℕ) (g : ℕ → Profile),
      (∀ i, Crossing (g i) ∧ Count (g i) (2*(i+N+1))) ∧
      LimitsAtInfinity Cf g ∧
      Tendsto (fun i => ((roots (g i)).ncard:ℝ)/(g i).H) atTop (𝓝 kappaStar) ∧
      Tendsto (fun i => ratio (g i)) atTop (𝓝 logCoefficient) := by
  obtain ⟨_,_,_,_,_,_,p,g⟩ := Spiral.parameters
  obtain ⟨m,d,y⟩ := p.family g
  obtain ⟨_,u,_⟩ := d.inlet
  obtain ⟨k,h⟩ := eventually_atTop.1 (d.crossings.and d.count)
  let j (i : ℕ) := i+k
  have e : Tendsto j atTop atTop := tendsto_atTop_mono (fun i => Nat.le_add_right i k) tendsto_id
  refine ⟨k+m,d.profile ∘ j,?_,?_,d.inflections.comp e,(Departure.sharp d).comp e⟩
  · intro i
    obtain ⟨r,s⟩ := h (j i) (Nat.le_add_left k i)
    rw [y,show j i+m=i+(k+m) by unfold j; omega] at s
    exact ⟨r,s⟩
  · rw [Cf,seed_inlet.agree u]
    exact (d.limits u).sub e

structure SharpFamily (g : ℕ → Profile) (σ : ℝ) (N : ℕ) : Prop where
  counts : ∀ i, Canonical (g i) σ ∧ Count (g i) (2*(i+N+1)) ∧ Evolves (g i)
  limits : UnitLimits Cf σ g
  length : Tendsto (fun i => ratio (g i)) atTop (𝓝 logCoefficient)

theorem optimal_rotations :
    ∃ (N : ℕ) (g : ℕ → Profile),
      (∀ σ : ℝ, ∀ e : σ^2=1, SharpFamily (units g e) σ N) ∧
      (∀ s i, (units g (σ:=-1) (by norm_num) i).X s =
        conj ((units g (σ:=1) (by norm_num) i).X s)) ∧
      ∀ (σ τ : ℝ) (e : σ^2=1) (h : τ^2=1) (i j : ℕ), i≠j →
        Separate (units g e i) (units g h j) := by
  obtain ⟨N,g,h,l,k,m⟩ := sharp_counts
  have a (i : ℕ) := (h i).1.dilation
  have f (σ : ℝ) (e : σ^2=1) : SharpFamily (units g e) σ N :=
    ⟨fun i => ⟨(h i).1.canonical e,(h i).2.canonical e,evolves _⟩,
      l.normalized a e k,Normalize.transfer l a e m⟩
  refine ⟨N,g,f,fun s i => opposite (g i) s,?_⟩
  intro σ τ e j x y u
  obtain ⟨v,c,_⟩ := (f σ e).counts x
  obtain ⟨w,d,_⟩ := (f τ j).counts y
  exact c.separate d v.primitive w.primitive (by omega)

end

/-! ## Read the joint limit at a peak of a unit-generator expander -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

open Spiral
variable {σ τ : ℝ}

theorem pitch_constant_eq : π/4*pitchConstant Cf= -cStar := by
  have h : (3*γ)^((1:ℝ)/6)=rootD := by
    rw [←D_sq,←Real.rpow_natCast_mul D_pos.le,rootD]
    norm_num
  rw [pitchConstant,h,cStar]
  have e := pi_pos
  field_simp

namespace SharpFamily
variable {N : ℕ} (f : SharpFamily P σ N)
include f

theorem critical : Critical P :=
  ⟨f.limits.amplitude,by rw [←Departure.length_identity];exact f.limits.length⟩

theorem absolute : Vanishing P := vanishing_of_ratio f.limits.amplitude f.length

theorem pitch_limit : Tendsto (fun n => pitch (P n)) atTop (𝓝 (-σ*cStar)) := by
  have h := (f.limits.sharp.mul f.limits.dilation).const_mul (π/4)
  rw [mul_one,mul_left_comm,pitch_constant_eq,mul_neg,←neg_mul] at h
  refine h.congr fun n => ?_
  have a := (P n).ap
  unfold pitch raise
  field_simp

theorem offset_zero (i : σ^2=1) : Tendsto (fun n => offset (P n)) atTop (𝓝 0) := by
  have q := f.critical.quantized.sub (f.pitch_limit.pow 2)
  rw [mul_pow,neg_sq,i,one_mul,sub_self] at q
  have h := q.sqrt
  rw [Real.sqrt_zero] at h
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine h.congr fun n => ?_
  rw [magnitude,add_sub_cancel_left,Real.sqrt_sq_eq_abs,Real.dist_eq,sub_zero]

theorem optimal : Tendsto (fun i => ((P i).c.period-minLength*(P i).A)*
    (P i).A^((1:ℝ)/3)/log (P i).A) atTop (𝓝 (2*cStar^2/(3*omega0))) :=
  f.length.congr (fun _ => ratio_eq _)

end SharpFamily

end

/-! ## A sharp uniform lower bound and prescribed primitive inflection counts -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

open Spiral
variable {σ τ : ℝ}

def Attaining (R ε σ : ℝ) (n : ℕ) (p : Profile) : Prop :=
  Canonical p σ ∧ Count p n ∧ Evolves p ∧ R<p.A ∧ |ratio p-logCoefficient|<ε

theorem sharp_even (R : ℝ) (v : 0<ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∃ p q,
      Attaining R ε 1 n p ∧ Attaining R ε (-1) n q ∧ ∀ s, q.X s=conj (p.X s) := by
  obtain ⟨N,g,k,h,_⟩ := optimal_rotations
  have t (σ : ℝ) (i : σ^2=1) :
      ∀ᶠ n in atTop, Attaining R ε σ (2*(n+N+1)) (units g i n) := by
    have f := k σ i
    filter_upwards [f.limits.amplitude.eventually (eventually_gt_atTop R),
      Metric.tendsto_nhds.mp f.length ε v] with n a b
    obtain ⟨r,s,e⟩ := f.counts n
    rw [Real.dist_eq] at b
    exact ⟨r,s,e,a,b⟩
  obtain ⟨m,l⟩ := eventually_atTop.1 ((t 1 (by norm_num)).and (t (-1) (by norm_num)))
  filter_upwards [eventually_ge_atTop (2*(m+N+1))] with n a
  rintro ⟨s,rfl⟩
  have y : s+s=2*(s-(N+1)+N+1) := by omega
  have j := l (s-(N+1)) (by omega)
  rw [y]
  exact ⟨_,_,j.1,j.2,fun x => h x _⟩

/-- The optimal uniform liminf over all closed profiles.
A minimizing sequence can be required to have unit generator,
primitive period and zero turning number. -/
def lowerConstants : Set ℝ :=
  {c | ∀ b<c, ∃ R : ℝ, ∀ p : Profile, R≤p.A → b<ratio p}

theorem optimal_lower : IsGreatest lowerConstants logCoefficient ∧ 0<logCoefficient := by
  refine ⟨⟨?_,?_⟩,coefficient_pos⟩
  · intro b v
    obtain ⟨R,_,k⟩ := logarithmic_liminf v
    exact ⟨R,fun p i => by rw [ratio_eq];exact k p i⟩
  intro b j
  by_contra! u
  obtain ⟨t,k,l⟩ := exists_between u
  obtain ⟨R,v⟩ := j t l
  obtain ⟨N,g,f,_,_⟩ := optimal_rotations
  have r := f 1 (by norm_num)
  obtain ⟨i,e,w⟩ := ((r.limits.amplitude.eventually (eventually_ge_atTop R)).and
    (r.length.eventually_lt_const k)).exists
  exact w.not_ge (v _ e).le

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.sharp_counts
#print axioms ClosedSimilarity.Limits.Excess.optimal_rotations
#print axioms ClosedSimilarity.Limits.Excess.SharpFamily.offset_zero
#print axioms ClosedSimilarity.Limits.Excess.SharpFamily.optimal
#print axioms ClosedSimilarity.Limits.Excess.sharp_even
#print axioms ClosedSimilarity.Limits.Excess.optimal_lower
