import SolitonClassification.NearMinimum.RegularWave
import SolitonClassification.Limits.HalfTranslation
import SolitonClassification.Limits.FullPhase
import SolitonClassification.Ray.PhaseIdentity

/-! # A common oscillator clock and the two signed phase lifts -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Spiral
namespace Wave

variable {Z : Motion} {a b s t x σ τ ε e : ℝ}

def Lit (Z : Motion) (a b : ℝ) := ∀ t ∈ Icc a b, 0<Z.w t

/-- Phase measured from the preceding increasing zero of the oscillator. -/
def angle (Z : Motion) (s e σ x : ℝ) :=
  Ray.ovalStart (σ*e*Z.m s)+e*(∫ t in s..x, Z.clock t)

theorem tick (h : 0<Z.w x) : ContinuousAt Z.clock x := by
  exact ((continuousAt_const.mul Z.r_c.continuousAt).div_const _).sub
    ((((Z.m_d h).continuousAt.mul Z.F_c.continuousAt)).div
      (continuousAt_const.mul Z.w_c.continuousAt) (mul_pos two_pos h).ne')

namespace Lit
variable (h : Lit Z a b)
include h

theorem neighborhood (g : x∈Icc a b) :
    ∃ c d, Icc a b ⊆ Icc c d ∧ x∈Ioo c d ∧ Lit Z c d := by
  have o := isOpen_lt (continuous_const (y:=(0:ℝ))) Z.w_c
  obtain ⟨l,r,_,p,q⟩ := exists_Icc_mem_subset_of_mem_nhds (o.mem_nhds (h _ g))
  rw [←mem_interior_iff_mem_nhds,interior_Icc] at p
  refine ⟨min a l,max b r,Icc_subset_Icc (min_le_left _ _) (le_max_left _ _),
    ⟨(min_le_right _ _).trans_lt p.1,p.2.trans_le (le_max_right _ _)⟩,?_⟩
  intro t j
  rcases le_or_gt a t with m|m
  · rcases le_or_gt t b with n|n
    · exact h t ⟨m,n⟩
    exact q ⟨p.1.le.trans (g.2.trans n.le),(le_max_iff.mp j.2).resolve_left n.not_ge⟩
  exact q ⟨(min_le_iff.mp j.1).resolve_left m.not_ge,m.le.trans (g.1.trans p.2.le)⟩

theorem cont : ContinuousOn Z.clock (Icc a b) :=
  fun _ i => (tick (h _ i)).continuousWithinAt

theorem integral (i : s∈Icc a b) (j : t∈Icc a b) : IntervalIntegrable Z.clock volume s t :=
  (h.cont.mono (uIcc_subset_Icc i j)).intervalIntegrable

theorem derivative (i : s∈Icc a b) (j : t∈Icc a b) (e σ : ℝ) :
    HasDerivAt (angle Z s e σ) (e*Z.clock t) t := by
  have g := ContinuousAt.stronglyMeasurableAtFilter (μ:=volume)
    (isOpen_lt continuous_const Z.w_c) (fun _ k => tick k) t (h _ j)
  exact ((intervalIntegral.integral_hasDerivAt_right (h.integral i j) g
    (tick (h _ j))).const_mul e).const_add _

end Lit
end Wave

end

/-! ## The signed phase gives the actual curvature and derivative at every point -/

section
open Excess Spiral
namespace Wave

variable {Z : Motion} {a b s t x σ τ ε e : ℝ}

theorem start_eq (Z : Motion) (s e σ : ℝ) : angle Z s e σ s=Ray.ovalStart (σ*e*Z.m s) := by
  simp [angle]

theorem initial (h : 0<Z.w s) (i : e^2=1) (k : σ^2=1) (v : 0≤σ*Z.v s) :
    M (angle Z s e σ s)=σ*e*Z.m s ∧ V (angle Z s e σ s)=σ*Z.v s := by
  rw [start_eq]
  refine Ray.upper_branch ?_ v
  rw [mul_pow,mul_pow,mul_pow,show σ^4=1 by rw [show 4=2*2 by rfl,pow_mul,k,one_pow],
    show e^4=1 by rw [show 4=2*2 by rfl,pow_mul,i,one_pow],k,one_mul,one_mul,one_mul]
  exact Z.normalized h

theorem Lit.lift (h : Lit Z a b) (u : s∈Icc a b) (i : e^2=1) (k : σ^2=1)
    (v : 0≤σ*Z.v s) (j : x∈Icc a b) :
    M (angle Z s e σ x)=σ*e*Z.m x ∧ V (angle Z s e σ x)=σ*Z.v x := by
  obtain ⟨c,d,f,l,m⟩ := h.neighborhood u
  let p := fun x => (M (angle Z s e σ x),V (angle Z s e σ x))
  let q := fun x => (σ*e*Z.m x,σ*Z.v x)
  have eq : EqOn p q (Icc c d) := by
    refine clock_unique (r:=fun t => e*Z.clock t) l
      (continuousOn_const.mul m.cont) ?_ ?_ (Prod.ext (initial (h _ u) i k v).1
        (initial (h _ u) i k v).2)
    · intro t g
      have r := m.derivative (f u) g e σ
      exact ((M_d _).comp t r).prodMk ((V_d _).comp t r)
    intro t g
    have r := m t g
    refine (((Z.m_d r).const_mul (σ*e)).prodMk ((Z.v_d r).const_mul σ)).congr_deriv ?_
    change (_,_) = (_, _)
    apply Prod.ext
    · change σ*e*(Z.v t*Z.clock t)=σ*Z.v t*(e*Z.clock t)
      ring
    change σ*(-2*Z.m t^3*Z.clock t)= -2*(σ*e*Z.m t)^3*(e*Z.clock t)
    rw [mul_pow,mul_pow,pow_succ σ 2,pow_succ e 2,i,k]
    linear_combination (2*σ*Z.m t^3*Z.clock t)*i
  exact Prod.mk.inj (eq (f j))

end Wave

end

/-! ## Exact half periods from opposite oscillator data -/

section
open Excess Spiral
namespace Wave

variable {Z : Motion} {a b s t x σ τ ε e : ℝ}

theorem fold (h : e^2=1) (p : M s= -e*M t) (q : V s=e*V t) (g : 0<t) :
    V (s+t)=e := by
  let A := fun x => (M (s+x),V (s+x))
  let B := fun x => (-e*M (t-x),e*V (t-x))
  have j : EqOn A B (Icc (-1) t) := by
    refine clock_unique (r:=fun _ => 1) (x:=0) ⟨by norm_num,g⟩ continuousOn_const ?_ ?_ ?_
    · intro x _
      have l := (hasDerivAt_id' x).const_add s
      exact ((M_d _).comp x l).prodMk ((V_d _).comp x l)
    · intro x _
      have l := (hasDerivAt_id' x).const_sub t
      refine ((((M_d _).comp x l).const_mul (-e)).prodMk
        (((V_d _).comp x l).const_mul e)).congr_deriv ?_
      apply Prod.ext
      · change -e*(V (t-x)* -1)=e*V (t-x)*1
        ring
      change e*(-2*M (t-x)^3* -1)= -2*(-e*M (t-x))^3*1
      linear_combination (-2*e*M (t-x)^3)*h
    simp only [A,B,add_zero,sub_zero,p,q]
  have m := (Prod.mk.inj (j (right_mem_Icc.mpr (by linarith only [g])))).2
  simpa only [sub_self,V_at_start,mul_one] using m

theorem half_bounds : 0<crest ∧ crest<cycle/2 := by
  have x := arc_shift_pi 0
  rw [zero_add,BernoulliGeometry.arc_zero,zero_add] at x
  rw [←x,←BernoulliGeometry.arc_zero]
  exact ⟨BernoulliGeometry.arc_strictMono (by linarith only [pi_pos]),
    BernoulliGeometry.arc_strictMono (by linarith only [pi_pos])⟩

theorem quarter : crest=cycle/4 := by
  obtain ⟨l,u⟩ := half_bounds
  have a := fold (s:=crest) (t:=crest) (e:= -1) (by norm_num)
    (by ring) (by rw [crest_data.2,mul_zero]) l
  have k := (Selected.half_motion (crest+crest)).2
  rw [a,neg_neg] at k
  obtain ⟨j,m,v⟩ := V_return k (by linarith)
  have j1 : j=1 := by
    by_contra! g
    have b : (2:ℝ)≤j := by exact_mod_cast (show 2≤j by omega)
    linarith only [v,u,mul_le_mul_of_nonneg_right b cycle_pos.le,cycle_pos]
  rw [j1,Nat.cast_one] at v
  linarith

end Wave

end

/-! ## Two signed phase lifts and their constant sum -/

section
open Excess Spiral
namespace Wave

variable {Z : Motion} {a b s t x σ τ ε e : ℝ}

def fwd (Z : Motion) (a σ x : ℝ) := angle Z a 1 σ x
def rev (Z : Motion) (b τ x : ℝ) := angle Z b (-1) τ x

def total (Z : Motion) (a b σ τ : ℝ) := fwd Z a σ b+rev Z b τ b

theorem quadrant (h : 0<Z.w s) (i : e^2=1) (k : σ^2=1)
    (m : 0<σ*e*Z.m s) (v : 0<σ*Z.v s) :
    angle Z s e σ s∈Ioo 0 crest := by
  constructor
  · rw [start_eq,Ray.ovalStart,←BernoulliGeometry.arc_zero]
    apply BernoulliGeometry.arc_strictMono
    exact arcsin_pos.mpr (mul_pos m (by positivity))
  refine lt_of_le_of_ne (by rw [start_eq]; exact (Ray.start_bound _).2) ?_
  intro t
  have p := (initial h i k v.le).2
  rw [t,crest_data.2] at p
  exact v.ne p

namespace Regular
variable (h : Regular Z a b σ τ)
include h

theorem lit : Lit Z a b := h.pos

theorem inc (g : x∈Icc a b) : M (fwd Z a σ x)=σ*Z.m x ∧ V (fwd Z a σ x)=σ*Z.v x := by
  simpa [fwd] using h.lit.lift (left_mem_Icc.mpr h.ordered.le) (e:=1)
    (by norm_num) h.first h.slope.le g

theorem back (g : x∈Icc a b) : M (rev Z b τ x)= -τ*Z.m x ∧ V (rev Z b τ x)=τ*Z.v x := by
  simpa [rev] using h.lit.lift (right_mem_Icc.mpr h.ordered.le) (e:= -1)
    (by norm_num) h.last h.exit.le g

theorem corners : fwd Z a σ a∈Ioo 0 crest ∧ rev Z b τ b∈Ioo 0 crest :=
  ⟨quadrant (h.pos a (left_mem_Icc.mpr h.ordered.le)) (by norm_num) h.first
    (by simpa using h.start) h.slope,
   quadrant (h.pos b (right_mem_Icc.mpr h.ordered.le)) (by norm_num) h.last
    (by simpa using h.stop) h.exit⟩

theorem derivative (g : x∈Icc a b) : HasDerivAt (fwd Z a σ) (Z.clock x) x := by
  change HasDerivAt (angle Z a 1 σ) _ _
  simpa only [one_mul] using h.lit.derivative (left_mem_Icc.mpr h.ordered.le) g 1 σ

theorem sum (g : x∈Icc a b) : fwd Z a σ x+rev Z b τ x=total Z a b σ τ := by
  have k := intervalIntegral.integral_add_adjacent_intervals
    (h.lit.integral (left_mem_Icc.mpr h.ordered.le) g)
    (h.lit.integral g (right_mem_Icc.mpr h.ordered.le))
  rw [total,rev,rev,fwd,fwd,start_eq,angle,angle,angle,intervalIntegral.integral_symm x b]
  linarith only [k]

theorem terminal : V (total Z a b σ τ)=σ*τ := by
  have i := right_mem_Icc.mpr h.ordered.le
  obtain ⟨r,s⟩ := h.inc i
  obtain ⟨u,v⟩ := h.back i
  refine fold (by rw [mul_pow,h.first,h.last,one_mul]) ?_ ?_ h.corners.2.1
  · rw [r,u]
    linear_combination (-σ*Z.m b)*h.last
  rw [s,v]
  linear_combination (-σ*Z.v b)*h.last

end Regular
end Wave

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Wave.Lit.derivative
#print axioms ClosedSimilarity.Limits.NearMinimum.Wave.Lit.lift
#print axioms ClosedSimilarity.Limits.NearMinimum.Wave.fold
#print axioms ClosedSimilarity.Limits.NearMinimum.Wave.quarter
#print axioms ClosedSimilarity.Limits.NearMinimum.Wave.Regular.inc
#print axioms ClosedSimilarity.Limits.NearMinimum.Wave.Regular.back
#print axioms ClosedSimilarity.Limits.NearMinimum.Wave.Regular.sum
#print axioms ClosedSimilarity.Limits.NearMinimum.Wave.Regular.terminal
